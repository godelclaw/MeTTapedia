"""Evaluate the original finite estimates without exponentiating gate counts."""

from decimal import Decimal as D, localcontext


def fixed(a, b):
    return (1/b).ln()/(b/a).ln()


def check(log_n, log_inv_gap):
    # Work with logs first. In particular n itself need never be materialized.
    g = (-log_inv_gap).exp()
    low, high = D("0.5")-g, D("0.5")+g
    r = g/log_n
    assert 8*r < low and 2*r.ln()+log_n >= D(4).ln()
    x, y = low-8*r, high+8*r
    u = 2/r
    lower = (2*log_n + fixed(x, y)*(log_n-(2*u/r).ln())
             - (8*u/r**3).ln() - (1/y).ln())
    upper = 2*log_n + D(96).ln() + fixed(low, high)*(log_n+D(32).ln()) + (1/high).ln()
    # Check that using a single loss variable gives the same lower estimate.
    loss = (4/r**2).ln()
    separate = 2*(log_n-loss) + fixed(x, y)*(log_n-loss) + y.ln()
    assert abs(lower-separate) <= abs(lower)*D("1e-35")
    assert lower < upper
    return lower*r, upper*r


def run():
    target = D(2).ln()/4
    for a in map(D, ("0", "0.1", "0.25", "0.4")):
        errors = []
        for l in map(D, (512, 1024, 2048, 4096)):
            with localcontext() as ctx:
                ctx.prec = int(l*a)+90
                # a = 0 uses gap 1/log n, the others use n^(-a).
                inv = l.ln() if a == 0 else l*a
                lo, hi = check(l, inv)
                errors.append(max(abs(lo-target*(1-2*a)), abs(hi-target)))
        assert all(x > y for x, y in zip(errors, errors[1:]))
        print("power", a, "lower", round(lo, 6), "upper", round(hi, 6),
              "limiting estimates", round(target*(1-2*a), 6), round(target, 6))
    # At exactly n^(-1/2), the pin-count condition fails at every large n.
    for l in map(D, (16, 512, 1024, 2048, 4096)):
        assert l-2*(l/2+l.ln()) < D(4).ln()


if __name__ == "__main__":
    run()
