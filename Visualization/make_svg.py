#!/usr/bin/env python3
"""Writes fcc-pyramid.svg: a pyramid of 55 balls of the face-centred cubic packing, rotating about its axis.

    python3 Visualization/make_svg.py

The picture is an animated SVG without scripts. The pyramid has five square layers of 25, 16, 9, 4 and 1
balls of radius 1, and every ball of an upper layer rests in the hollow between four balls of the layer below:
Kepler's stack of cannonballs. After a rotation of 45 degrees about the vertical axis, the centres are points of
`fcc 1` of `Lean/Showcase.lean`. A rotation of 90 degrees maps the pyramid to itself, so the animation only
stores a quarter turn and repeats it: every ball then stands where another ball of its layer stood, and the
picture is the same. Between the stored positions the browser interpolates.

The balls are drawn in one fixed order. Of two balls whose pictures overlap, the nearer one has to be drawn
later; the program collects these conditions at the stored positions and between them, during the whole quarter
turn, and sorts the balls accordingly. Two touching balls change places in depth only when their pictures just
touch, and near that moment they overlap by less than a pixel; so, seen from the elevation below, one order
serves the whole quarter turn. The program checks this. It uses the standard library of Python only.
"""
import itertools
import math
import os

# ---- the pyramid ----------------------------------------------------------------------------------
LAYERS = 5
GAP = math.sqrt(2)                       # the height of a layer above the layer below
BALLS = []                               # (x, y, z, layer); the balls have radius 1
for k in range(LAYERS):
    n = LAYERS - k
    BALLS += [(2 * i - (n - 1), 2 * j - (n - 1), k * GAP, k) for i in range(n) for j in range(n)]
N = len(BALLS)
assert N == 55 and [sum(b[3] == k for b in BALLS) for k in range(LAYERS)] == [25, 16, 9, 4, 1]

# a packing: distinct centres have distance at least 2; a ball of an upper layer touches four balls below
assert all(math.dist(a[:3], b[:3]) > 2 - 1e-9 for a, b in itertools.combinations(BALLS, 2))
assert all(sum(abs(math.dist(a[:3], b[:3]) - 2) < 1e-9 for b in BALLS if b[3] == a[3] - 1) == 4
           for a in BALLS if a[3] > 0)
# rotated by 45 degrees, the centres are the points sqrt 2 (a, b, c) with a + b + c even (`fcc 1`)
for x, y, z, k in BALLS:
    a, b, c = (x - y) / 2, (x + y) / 2, z / GAP
    assert all(abs(t - round(t)) < 1e-9 for t in (a, b, c)) and round(a + b + c) % 2 == 0

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY = 238, 196                        # the place of the target point in the picture
SCALE = 27.0                             # pixels per unit length at the target point
DIST = 36.0                              # the distance of the camera from the target point
ELEV = math.radians(32)                  # its elevation
TARGET = (0.0, 0.0, 2.2)                 # the point that the camera looks at
START = math.radians(0)                  # the rotation of the first picture
STEPS = 36                               # stored positions per quarter turn: every 2.5 degrees
DUR = "13s"                              # the time of a quarter turn

PAGE, INK, INK2, MUTED = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69"
BLUE, GREEN = "#2a78d6", "#149a6b"
COLOR = [BLUE if k % 2 == 0 else GREEN for k in range(LAYERS)]

FOCAL = SCALE * DIST
CAM = (math.cos(ELEV), 0.0, math.sin(ELEV))                  # the direction from the target to the camera
RIGHT = (0.0, 1.0, 0.0)
UPV = (-math.sin(ELEV), 0.0, math.cos(ELEV))
EYE = tuple(TARGET[i] + DIST * CAM[i] for i in range(3))


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def place(theta):
    """The centres after a rotation by `theta` about the vertical axis."""
    c, s = math.cos(theta), math.sin(theta)
    return [(c * x - s * y, s * x + c * y, z) for x, y, z, _ in BALLS]


def project(p):
    """The place of a centre in the picture, and the radius of the picture of its ball."""
    q = tuple(p[i] - TARGET[i] for i in range(3))
    s = FOCAL / (DIST - dot(q, CAM))
    return CX + s * dot(q, RIGHT), CY - s * dot(q, UPV), s


def frame(theta):
    pts = place(theta)
    return [project(p) for p in pts], [math.dist(p, EYE) for p in pts]


ANGLES = [START + j * (math.pi / 2) / STEPS for j in range(STEPS + 1)]
FRAMES = [frame(t) for t in ANGLES]

TOL = 0.25                               # overlaps of less than this many pixels are not visible


def pictures(substeps):
    """The pictures that the browser shows, at the stored positions and between them (it interpolates the
    centres and radii of the discs), each with the distances of the centres from the camera."""
    for j in range(STEPS):
        for u in range(substeps + (j == STEPS - 1)):
            t = u / substeps
            (xy0, _), (xy1, _) = FRAMES[j], FRAMES[j + 1]
            disc = [tuple(a + (b - a) * t for a, b in zip(xy0[i], xy1[i])) for i in range(N)]
            yield disc, frame(ANGLES[j] + t * (ANGLES[j + 1] - ANGLES[j]))[1]


def overlaps(disc):
    for a, b in itertools.combinations(range(N), 2):
        d = disc[a][2] + disc[b][2] - math.hypot(disc[a][0] - disc[b][0], disc[a][1] - disc[b][1])
        if d > 0:
            yield a, b, d


def drawing_order():
    """An order in which the nearer of two overlapping balls comes later, in all pictures of the quarter
    turn; among the balls that are free to come next, the farthest one in the middle of the turn."""
    later = {i: set() for i in range(N)}
    for disc, depth in pictures(8):
        for a, b, d in overlaps(disc):
            if d > TOL:
                far, near = (a, b) if depth[a] > depth[b] else (b, a)
                later[far].add(near)
    _, middle = frame(START + math.pi / 4)
    before = [sum(i in later[f] for f in range(N)) for i in range(N)]
    free = [i for i in range(N) if before[i] == 0]
    order = []
    while free:
        free.sort(key=lambda i: middle[i])
        i = free.pop()
        order.append(i)
        for k in later[i]:
            before[k] -= 1
            if before[k] == 0:
                free.append(k)
    assert len(order) == N, "no single order of drawing serves the whole quarter turn"
    return order


ORDER = drawing_order()


def check_order(substeps=24):
    """The largest overlap of two balls drawn in the wrong order, in pixels, with a finer sampling."""
    rank = {i: r for r, i in enumerate(ORDER)}
    worst = 0.0
    for disc, depth in pictures(substeps):
        for a, b, d in overlaps(disc):
            if (depth[a] < depth[b]) != (rank[a] > rank[b]):
                worst = max(worst, d)
    return worst


def check_loop():
    """After a quarter turn the picture is the first picture: every ball stands where a ball of its layer stood."""
    first, last = FRAMES[0][0], FRAMES[-1][0]
    for i in range(N):
        j = min(range(N), key=lambda t: math.dist(last[i], first[t]))
        assert math.dist(last[i], first[j]) < 1e-6 and BALLS[i][3] == BALLS[j][3]


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def mix(color, other, t):
    a = [int(color[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(other[i:i + 2], 16) for i in (1, 3, 5)]
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def gradient(name, color, shade):
    """A ball lit from the upper left; `shade` darkens the balls of the lower layers a little."""
    base = mix(color, "#000000", shade)
    stops = [(0, mix(base, "#ffffff", 0.66)), (.42, base), (1, mix(base, "#000000", 0.42))]
    return (f'<radialGradient id="{name}" cx=".35" cy=".3" r=".78">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{c}"/>' for o, c in stops)
            + "</radialGradient>")


def balls():
    out = []
    for i in ORDER:
        k = BALLS[i][3]
        values = {attr: ";".join(num(fr[0][i][c], 1 if c < 2 else 2) for fr in FRAMES)
                  for attr, c in (("cx", 0), ("cy", 1), ("r", 2))}
        first = FRAMES[0][0][i]
        anims = "".join(f'<animate attributeName="{attr}" dur="{DUR}" repeatCount="indefinite" values="{v}"/>'
                        for attr, v in values.items())
        out.append(f'<circle cx="{num(first[0])}" cy="{num(first[1])}" r="{num(first[2], 2)}" '
                   f'fill="url(#l{k})">{anims}</circle>')
    return out


TX = 506                                 # the left edge of the text


def legend(y, layer, text):
    return (f'<circle cx="{TX + 6}" cy="{y - 5}" r="5.5" fill="url(#l{layer})"/>'
            f'<text x="{TX + 23}" y="{y}">{text}</text>')


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    ground = project((0.0, 0.0, -1.0))
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
        f'font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">A pyramid of 55 balls of the face-centred cubic packing</title>',
        '<desc id="d">Five square layers of 25, 16, 9, 4 and 1 balls, rotating about the vertical axis; every '
        'ball of an upper layer rests in the hollow between four balls of the layer below. No packing of '
        'congruent balls has a greater density than this packing, whose density is pi over the square root of '
        '18, about 0.7405.</desc>',
        "<defs>",
        *[gradient(f"l{k}", COLOR[k], 0.05 * (LAYERS - 1 - k)) for k in range(LAYERS)],
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".3"/>'
        '<stop offset=".55" stop-color="#141a2a" stop-opacity=".12"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>',
        "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" '
        'stroke-opacity=".1"/>',
        f'<ellipse cx="{num(ground[0])}" cy="{num(ground[1] + 4)}" rx="{num(6.8 * ground[2])}" '
        f'ry="{num(6.8 * ground[2] * math.sin(ELEV))}" fill="url(#shadow)"/>',
        '<g stroke="#0b1a33" stroke-opacity=".16" stroke-width=".7">', *balls(), "</g>",
        # the text, in the manner of the pictures of the Thomson problem
        f'<text x="{TX}" y="96" font-size="13" fill="{MUTED}">Kepler conjecture</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35">'
        f'<tspan x="{TX}" y="128">Face-centred cubic</tspan><tspan x="{TX}" y="156">packing of balls</tspan></text>',
        f'<g font-size="14" fill="{INK2}">',
        legend(200, 0, "Square layers of 25, 9 and 1 balls"),
        legend(228, 1, "Layers of 16 and 4 balls in the hollows"),
        "</g>",
        f'<line x1="{TX}" y1="256" x2="{W - 44}" y2="256" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="286" font-size="12" fill="{MUTED}">Maximal packing density</text>',
        f'<text x="{TX}" y="320" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">'
        'π/√18 ≈ 0.7405</text>',
        "</svg>",
    ]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fcc-pyramid.svg")
    check_loop()
    worst = check_order()
    assert worst < 0.5, f"balls drawn in the wrong order overlap by {worst:.2f} pixels"
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes; largest overlap in the wrong order", f"{worst:.3f}", "pixels")
