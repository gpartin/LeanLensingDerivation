"""Arithmetic cross-check, using the 2 by 2 impedance matrix in bond coordinates.

This script solves a static algebraic matching problem. It never evolves a
field or fits a parameter. Exact intervals and signs are proved in Lean.
"""
from decimal import Decimal as D, localcontext


def check():
    with localcontext() as ctx:
        ctx.prec = 75
        x = (D("15.130466")/19)**2
        slope = 15*(x-1)**4
        z = (slope*x-3*(x-1)**5)/(D("1.5")*(1-slope))
        t = z.sqrt()
        # C is the positive square root of [[1,t],[t,x+z]].
        det = x.sqrt()
        scale = (1+x+z+2*det).sqrt()
        a, b, d = (1+det)/scale, t/scale, (x+z+det)/scale
        tol = D("1e-65")
        assert abs(a*a+b*b-1) < tol
        assert abs(b*(a+d)-t) < tol and abs(d*d+b*b-x-z) < tol
        # Solve (C+I) R = (C-I) (1,0) by direct elimination.
        delta = (a+1)*(d+1)-b*b
        u = ((a-1)*(d+1)-b*b)/delta
        v = 2*b/delta
        returned = u*u+v*v
        y = (1+u, v)
        flux = y[0]*(1-u)-y[1]*v
        assert abs(1-returned-flux) < tol
        gap = ((a-d)**2+4*b*b).sqrt()
        speeds = [(a+d+gap)/2, (a+d-gap)/2]
        powers, coefficients = [], []
        for c in speeds:
            # Unit eigenvector parallel to (b,c-a). Project the outgoing
            # stress and its conjugate rate separately.
            e = (b,c-a)
            power = ((y[0]*e[0]+y[1]*e[1])*((1-u)*e[0]-v*e[1])
                     / (e[0]**2+e[1]**2))
            powers.append(power)
            # Differentiate the eigenvalue by the symmetric quadratic form.
            off = -slope/(2*t)
            dsq = (2*off*e[0]*e[1]+(1-slope)*e[1]**2)/(e[0]**2+e[1]**2)
            coefficients.append(-2*x*dsq/c**2)
        assert abs(sum(powers)-flux) < tol
        fast, slow = coefficients
        crossover = fast/(fast-slow)
        share = powers[1]/flux
        mean = sum(p*k for p,k in zip(powers,coefficients))/flux
        assert D("0.3803") < share < D("0.3806")
        assert D("0.01444") < crossover < D("0.01446")
        assert D("-0.755") < mean < D("-0.753")
        assert abs(fast+slow+2) < tol
        for key, val in zip(("reflected", "fast", "slow", "slow share", "threshold",
                             "fast coefficient", "slow coefficient", "mean coefficient"),
                            (returned, *powers, share, crossover, fast, slow, mean)):
            print(f"{key:20} {val:+.12f}")


if __name__ == "__main__":
    check()
