"""Independent static arithmetic for the two edge projections and source sign."""
from decimal import Decimal as D, localcontext


def check():
    with localcontext() as ctx:
        ctx.prec = 70
        r = D("15.130466")
        x = (r / 19) ** 2
        slope = 15 * (x - 1) ** 4
        z = (slope * x - 3 * (x - 1) ** 5) / (D("1.5") * (1 - slope))
        # Remove the local relative phase by a unitary change of basis.
        a, b, d = 1 + z, -(x * z).sqrt(), x
        gap = ((a - d) ** 2 + 4 * b * b).sqrt()
        f, l = (a + d + gap) / 2, (a + d - gap) / 2
        assert abs(f * l - x) < D("1e-60")
        # Project on (b, l-a), using the original field norm.
        def share(u, v):
            return ((b * u + (l - a) * v) ** 2 /
                    ((b * b + (l - a) ** 2) * (u * u + v * v)))
        first = share(1, 0)
        second = share(a, b)
        assert D("0.18454") < first < D("0.18455")
        assert D("0.02818") < second < D("0.02819")
        # Fractional derivative of r^2 * population per unit fractional dent.
        response = 2 * (x * slope / z - 1)
        assert D("-0.034") < response < D("-0.032")
        assert D(2) / 361 * (1 + (38 + 16) * D(38) / 361) < D(1) / 20
        print(f"First local fraction   {first:.12f}")
        print(f"Second local fraction  {second:.12f}")
        print(f"Far relative slope     {response:.12f}")


if __name__ == "__main__":
    check()
