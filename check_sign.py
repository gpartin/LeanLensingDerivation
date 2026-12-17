"""Independent local optical check. No time evolution or fitted coefficients."""
from decimal import Decimal as D, localcontext


def check():
    with localcontext() as context:
        context.prec = 80
        radius = D("15.130466")
        q = 19**2

        def well(r):
            return 3 * (r*r - q)**5 / 19**8

        slope = 15 * (radius**2 - q)**4 / 19**8
        bath = (slope*radius**2 - well(radius)) / (D("1.5")*(1-slope))
        load = bath + well(radius)

        def speed(dent, frozen):
            r = radius*(1-dent)
            pop = bath if frozen else load - well(r)
            a, b, c = 1 + pop/q, -r*pop.sqrt()/q, r*r/q
            return ((a + c + ((a-c)**2 + 4*b*b).sqrt()) / 2).sqrt()

        for frozen in (False, True):
            for h in (D("1e-12"), D("1e-24")):
                value = (speed(h, frozen)-speed(-h, frozen))/(h*speed(D(0), frozen))
                print(f"frozen={frozen} step={h} signed coefficient={value:.12f}")
                if frozen:
                    assert D("-0.370") < value < D("-0.369")
                else:
                    assert D("0.02975") < value < D("0.02976")


if __name__ == "__main__":
    check()
