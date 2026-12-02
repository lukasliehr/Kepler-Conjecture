#!/usr/bin/env python3
"""make_figure.py : writes fcc_contact_graph.svg, the plane graph of the twelve balls that touch a
ball in the face-centred cubic packing (radial projection to the unit sphere, then stereographic
projection from the centre of one square, which becomes the outer face; edges drawn straight).  Its faces are 8 triangles and 6 squares; with all twelve points at distance 2 this is
the configuration in which the main estimate L(V,v) <= 12 is attained, and the weights tau of its
faces add up to tau_0 = 4 pi - 20 sol_0 (Lemma 'target' of the text)."""
import math

# the twelve unit vectors (+-1,+-1,0)/sqrt2 and permutations: the cuboctahedron
pts = []
for a in (1, -1):
    for b in (1, -1):
        pts += [(a, b, 0), (a, 0, b), (0, a, b)]
pts = [tuple(c / math.sqrt(2) for c in p) for p in pts]
# rotate so that the centre of a square face, (0,0,1), points away from the viewer (south pole
# projection centre at the north pole would put that square at infinity): project from (0,0,1)
# after a small tilt so the drawing is symmetric
def rot(p, ax, ang):
    c, s = math.cos(ang), math.sin(ang); x, y, z = p
    if ax == 'x': return (x, c * y - s * z, s * y + c * z)
    if ax == 'y': return (c * x + s * z, y, -s * x + c * z)
    return (c * x - s * y, s * x + c * y, z)
pts = [rot(rot(p, 'z', math.pi / 4), 'x', 0.0) for p in pts]
edges = [(i, j) for i in range(12) for j in range(i + 1, 12)
         if abs(sum((pts[i][k] - pts[j][k]) ** 2 for k in range(3)) - 1.0) < 1e-9]
assert len(edges) == 24
def stereo(p):
    x, y, z = p
    d = 1.0 - z
    return (x / d, y / d)
def slerp(p, q, t):
    om = math.acos(max(-1.0, min(1.0, sum(a * b for a, b in zip(p, q)))))
    s = math.sin(om)
    return tuple((math.sin((1 - t) * om) * a + math.sin(t * om) * b) / s for a, b in zip(p, q))
# the square face around the north pole maps to the outer face; scale the drawing
S, C = 98.0, 255.0
def scr(u): return (C + S * u[0], C - S * u[1])
out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 520 520" width="520" height="520">',
       '<rect width="520" height="520" fill="white"/>']
for i, j in edges:      # straight-line drawing of the projected plane graph
    (x1, y1), (x2, y2) = scr(stereo(pts[i])), scr(stereo(pts[j]))
    out.append('<line x1="%.2f" y1="%.2f" x2="%.2f" y2="%.2f" stroke="#1f4e79" stroke-width="2.2"/>' % (x1, y1, x2, y2))
for p in pts:
    x, y = scr(stereo(p))
    out.append('<circle cx="%.2f" cy="%.2f" r="6.5" fill="#c0392b" stroke="white" stroke-width="1.5"/>' % (x, y))
out.append('<text x="260" y="505" font-family="sans-serif" font-size="14" text-anchor="middle" '
           'fill="#333">12 touching balls (fcc): 8 triangles and 6 squares, one square outside</text>')
out.append('</svg>')
open('fcc_contact_graph.svg', 'w').write('\n'.join(out) + '\n')
print('wrote fcc_contact_graph.svg with %d vertices and %d edges' % (len(pts), len(edges)))
