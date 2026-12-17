"""Independent C19 path counting and exact first-order algebra. No evolution."""
from fractions import Fraction as Q
from itertools import product


def main():
    steps = {v: (2 if sum(map(abs, v)) == 1 else 1)
             for v in product((-1, 0, 1), repeat=3) if 1 <= sum(map(abs, v)) <= 2}
    assert len(steps) == 18
    depth = lambda v: v[1] + v[2]
    rise = [v for v in steps if depth(v) == 1]
    top = (0, 1, 1)
    assert [v for v in steps if depth(v) == 2] == [top]
    assert len(rise) == 6
    assert sum(steps[v] ** 2 for v in rise) == 12
    routes = {}
    for a, b in product(steps, repeat=2):
        end = tuple(x+y for x, y in zip(a, b))
        if depth(end) == 3:
            routes.setdefault(end, set()).add((a, b))
    assert len(routes) == 6
    for d in rise:
        end = tuple(x+y for x, y in zip(top, d))
        assert routes[end] == {(top, d), (d, top)}
        assert steps[d] == steps[d[0], d[2], d[1]]
    # Work is the first vector dotted with the sum of both path vectors.
    # Scale out sqrt(ambient population) from the second coordinate.
    r = Q(7565233, 500000)
    k = Q(361)
    slope = 15*(r*r/k-1)**4
    bath = (slope*r*r-3*k*(r*r/k-1)**5)/(Q(3, 2)*(1-slope))
    vec = (1+bath/k, -r/k)

    def dot(x, y):
        return x[0]*y[0] + bath*x[1]*y[1]

    # Change the receiver only, then the alternate intermediate only.
    receiver = 4*dot(vec, (r*slope/k, 1/k))
    alternate = dot(vec, (r*slope/k, -r*r*slope/(k*bath)))
    base = 2*dot(vec, vec)
    assert receiver == 4*r*(k*slope+bath*(slope-1))/k**2 > 0
    assert alternate == r*slope*(k+bath+r*r)/k**2 > 0
    assert base == 2+4*bath/k+(bath+r*r)*(2*bath)/k**2
    print("18 offsets, 6 endpoints, 12 paths, 3 reflected pairs")
    print(f"Receiver {float(receiver):.12f}, alternate {float(alternate):.12f}")
    print(f"Forward baseline per unit scale {float(36*base):.12f}")


if __name__ == "__main__":
    main()
