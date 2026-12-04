#!/usr/bin/env python3
"""build.py [-j N] [-k] [--reserve GB] [--prefix P] [MODULE ...] -- compile modules of this project with `lean -o`, without lake.

The script is for a machine where the libraries of Lean4CAP and Mathlib are already built and must not be
written to (the server of the runs): it reads them through LEAN_PATH and writes only into `build/`.
A module is recompiled if its `.olean` is older than its source or than the `.olean` of an import from this
project.  Without arguments all modules below `Kepler/` are built; with arguments, these modules and their
imports.  `-k` continues after an error.  The time, the CPU time and the peak memory of every compilation are
appended to `build/times.txt`.  `--prefix P` builds all modules whose name starts with P.

Memory (the machine of the runs is shared): a compilation starts only while the available memory of the machine
exceeds `--reserve` GB (default 10) plus `--jobmem` GB (default 1.5), and at most one compilation starts every
`--stagger` seconds (default 1.5), so that the memory of the last one is visible before the next one starts.  If
the available memory falls below half of the reserve, the compilation that started last is stopped and queued
again.

Environment: CAP_ROOT (default ~/Lean4CAP), LEAN (default: lean).
"""
import os, re, subprocess, sys, time, resource
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CAP = os.environ.get('CAP_ROOT', os.path.expanduser('~/Lean4CAP'))
LEAN = os.environ.get('LEAN', 'lean')
BUILD = os.path.join(ROOT, 'build')

def lean_path():
    dirs = [BUILD, os.path.join(CAP, '.lake/build/lib/lean')]
    pk = os.path.join(CAP, '.lake/packages')
    if os.path.isdir(pk):
        for p in sorted(os.listdir(pk)):
            d = os.path.join(pk, p, '.lake/build/lib/lean')
            if os.path.isdir(d): dirs.append(d)
    return ':'.join(dirs)

def src(mod): return os.path.join(ROOT, mod.replace('.', '/') + '.lean')
def olean(mod): return os.path.join(BUILD, mod.replace('.', '/') + '.olean')

IMP = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)')
def imports(mod):
    """the imports of a module: the lines `import ...` at the start of the file (all of them: the tree of a
    large entry imports thousands of modules)"""
    out = []
    with open(src(mod)) as f:
        for line in f:
            m = IMP.match(line)
            if m: out.append(m.group(1)); continue
            t = line.strip()
            if t == '' or t == 'module' or t.startswith('--'): continue
            break
    return [m for m in out if os.path.exists(src(m))]

def all_modules():
    out = []
    for d, _, fs in os.walk(os.path.join(ROOT, 'Kepler')):
        for f in fs:
            if f.endswith('.lean'):
                out.append(os.path.relpath(os.path.join(d, f), ROOT)[:-5].replace('/', '.'))
    if os.path.exists(os.path.join(ROOT, 'Kepler.lean')): out.append('Kepler')
    return sorted(out)

def closure(mods):
    deps = {}; todo = list(mods)
    while todo:
        m = todo.pop()
        if m in deps: continue
        deps[m] = imports(m); todo.extend(deps[m])
    return deps

PROCS = {}; KILLED = set()

def compile_one(mod):
    os.makedirs(os.path.dirname(olean(mod)), exist_ok=True)
    env = dict(os.environ, LEAN_PATH=lean_path())
    cmd = ['/usr/bin/time', '-f', 'TIME %e %U %M', LEAN, '-R', ROOT, '-o', olean(mod),
           '-i', olean(mod)[:-6] + '.ilean', src(mod)]
    pr = subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                          start_new_session=True)
    PROCS[mod] = pr
    txt, _ = pr.communicate()
    PROCS.pop(mod, None)
    out = txt.strip().split('\n')
    tl = [l for l in out if l.startswith('TIME ')]
    msg = '\n'.join(l for l in out if not l.startswith('TIME '))
    stat = tl[-1].split()[1:] if tl else ['?', '?', '?']
    if mod not in KILLED:
        with open(os.path.join(BUILD, 'times.txt'), 'a') as f:
            f.write('%s wall=%s user=%s rssKB=%s rc=%d\n' % (mod, stat[0], stat[1], stat[2], pr.returncode))
    return mod, pr.returncode, msg, stat

def mem_available_gb():
    for line in open('/proc/meminfo'):
        if line.startswith('MemAvailable:'): return int(line.split()[1]) / 1048576.0
    return 1e9

def main():
    args = sys.argv[1:]; jobs = 4; keep = False; mods = []; reserve = 10.0; jobmem = 1.5; stagger = 1.5
    while args:
        a = args.pop(0)
        if a == '-j': jobs = int(args.pop(0))
        elif a == '-k': keep = True
        elif a == '--reserve': reserve = float(args.pop(0))
        elif a == '--jobmem': jobmem = float(args.pop(0))
        elif a == '--stagger': stagger = float(args.pop(0))
        elif a == '--prefix':
            pre = args.pop(0); mods.extend(m for m in all_modules() if m.startswith(pre))
        else: mods.append(a.replace('/', '.').removesuffix('.lean'))
    os.makedirs(BUILD, exist_ok=True)
    deps = closure(mods or all_modules())
    done = {}; failed = set()
    def stale(m):
        o = olean(m)
        if not os.path.exists(o): return True
        t = os.path.getmtime(o)
        return os.path.getmtime(src(m)) > t or any(os.path.getmtime(olean(d)) > t for d in deps[m] if os.path.exists(olean(d)))
    # modules become ready when all their imports are done
    rdeps = {m: [] for m in deps}; left = {}
    for m, ds in deps.items():
        left[m] = len(ds)
        for d in ds: rdeps[d].append(m)
    from collections import deque
    ready = deque(sorted(m for m in deps if left[m] == 0)); nleft = len(deps)
    order = []; last_start = 0.0; stop = False
    def finish(m, built, ok=True):
        nonlocal nleft
        nleft -= 1
        if ok: done[m] = built
        for r in rdeps[m]:
            left[r] -= 1
            if left[r] == 0: ready.append(r)
    with ThreadPoolExecutor(jobs) as ex:
        running = {}
        while (ready and not stop) or running:
            while ready and not stop:
                m = ready[0]
                if any(d in failed for d in deps[m]):
                    ready.popleft(); failed.add(m); print('SKIP', m); finish(m, False, ok=False); continue
                if not (any(done[d] for d in deps[m]) or stale(m)):
                    ready.popleft(); finish(m, False); continue
                if len(running) >= jobs: break
                now = time.time()
                if running and (now - last_start < stagger or mem_available_gb() < reserve + jobmem): break
                ready.popleft(); last_start = now; order.append(m)
                running[m] = ex.submit(compile_one, m)
                break
            if len(running) > 1 and mem_available_gb() < reserve / 2:      # stop the youngest compilation
                young = [m for m in reversed(order[-64:]) if m in running and m in PROCS]
                if young:
                    m = young[0]; KILLED.add(m)
                    try: os.killpg(PROCS[m].pid, 9)
                    except Exception: pass
                    print('STOP', m, '(available memory %.1f GB)' % mem_available_gb()); sys.stdout.flush()
                    time.sleep(3)
            fin = [m for m, f in running.items() if f.done()]
            if not fin:
                time.sleep(0.05); continue
            for m in fin:
                mod, rc, msg, stat = running.pop(m).result()
                if mod in KILLED:
                    KILLED.discard(mod); ready.appendleft(mod); continue
                if rc == 0:
                    print('OK   %s  wall=%ss user=%ss rss=%sMB' % (mod, stat[0], stat[1], (int(stat[2]) // 1024) if stat[2].isdigit() else '?'))
                    if msg: print(msg)
                    finish(mod, True)
                else:
                    failed.add(mod); print('FAIL', mod); print(msg); finish(mod, False, ok=False)
                    if not keep: stop = True
            sys.stdout.flush()
    sys.exit(1 if failed else 0)

if __name__ == '__main__':
    main()
