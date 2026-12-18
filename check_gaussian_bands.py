"""Integer contour certificate for the Gaussian integral via D.
Analytic and rounding bounds are in GaussianBands.md. Run without -O.
"""
from check_alternating_lock import I, S, one, pi, series

DEG = 220
ERR = S // 10**22
if not __debug__:
    raise RuntimeError("Assertions are required")


def grid():
    for sign, count in ((-1, 180*24), (1, 5*24)):
        step = series(I(sign*S).over(48))
        root = one
        for j in range(count+1):
            if j or sign == 1:
                w = pi*root*root
                r = series((-w).over(1024))
                for _ in range(10):
                    r = r*r
                kernel = (I(2*S)*pi*r*(one-r))/((one+r)*(one+r*r))
                yield sign*j, (root*kernel).over(24)
            root = root*step


def expansion(t, nodes):
    angle = I(t*S).over(48)
    c, s = series(angle, 0, 2), series(angle, 1, 2)
    powers = []
    for _ in range(13):
        c, s = c*c-s*s, c*s+s*c
        powers.append((c, s))
    re, im = [0]*(DEG+1), [0]*(DEG+1)
    for j, weight in nodes:
        c, s = one, I(0)
        assert abs(j) < 2**len(powers)
        for bit, (ca, sa) in enumerate(powers):
            if abs(j) & (1 << bit):
                c, s = c*ca-s*sa, s*ca+c*sa
        u, v = weight*c, weight*(s if j >= 0 else -s)
        assert max(u.hi-u.lo, v.hi-v.lo) <= S//10**88
        a, b = u.lo, v.lo
        for m in range(DEG+1):
            re[m] += a
            im[m] += b
            a = a*j//(24*(m+1))
            b = b*j//(24*(m+1))
    return list(zip(re, im))


def winding(poly):
    # Coordinates below are integer multiples of 1/S.
    bound = 0
    for j in range(DEG, 0, -1):
        a, b = poly[j]
        bound = (3*bound+3)//4 + j*(abs(a)+abs(b))

    def value(x, y):
        a, b = poly[-1]
        for c, d in reversed(poly[:-1]):
            a, b = c+(x*a-y*b)//S, d+(y*a+x*b)//S
        return a, b

    vertices = []

    def segment(x, y, u, v, depth=0):
        assert depth < 60
        a, b = value(x, y)
        length = abs(u-x)+abs(v-y)
        if max(abs(a), abs(b)) > ERR + 100 + (bound*length+S-1)//S:
            vertices.append((a, b))
            return
        assert (x+u)%2 == (y+v)%2 == 0
        h, k = (x+u)//2, (y+v)//2
        segment(x, y, h, k, depth+1)
        segment(h, k, u, v, depth+1)

    x, y = 11*S//20, S//2
    assert x*x+y*y < (3*S//4)**2
    corners = [(-x,-y), (x,-y), (x,y), (-x,y), (-x,-y)]
    for a, b in zip(corners, corners[1:]):
        segment(*a, *b)
    index = 0
    for (a,b), (c,d) in zip(vertices, vertices[1:]+vertices[:1]):
        det = a*d-b*c
        if b <= 0 < d and det > 0:
            index += 1
        if d <= 0 < b and det < 0:
            index -= 1
    return index, len(vertices)


if __name__ == "__main__":
    nodes = list(grid())
    assert len(nodes) == 4441
    for t in range(27):
        count, edges = winding(expansion(t, nodes))
        print(f"center {t}: winding {count}, edges {edges}", flush=True)
        assert count == {9:2, 14:1, 18:2, 21:1, 25:1}.get(t, 0)
