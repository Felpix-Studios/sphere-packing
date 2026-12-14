"""The radial comparisons used by the pairing check."""
from fractions import Fraction
from flint import arb, ctx, fmpq
ctx.prec = 160

def q(n, d=1):
    return arb(fmpq(n, d))


def radial_bounds():
    rim = q(8).sqrt()
    gap = rim-2
    r0 = q(68, 25)
    sigma = q(461, 12500)
    bmax = rim-r0
    assert bmax/4 < q(17, 625)
    assert (r0-rim/2)/(2*r0*rim) > q(1, 12)
    c = q(23, 250)
    assert 1/(4*r0) < c
    for cap, count, k, loss, floor in [
        (sigma, 54, q(6, 25), q(69, 20), q(103, 100)),
        (q(12158, 10**6), 29, q(2469, 10000), q(446, 125), q(227, 200)),
    ]:
        assert (2-rim*cap/r0)/(4*(2+cap)) > k
        assert (1-(1-cap/gap)**3)/cap > loss
        demand = k*k*gap**3*loss/bmax-2*k*c*cap*count*bmax
        assert demand > floor
    for x, floor in [(q(2, 25), q(13, 4)), (q(1, 2), q(7, 4)),
                     (q(18, 25), q(1, 20))]:
        base = rim*(1-x/2)
        assert base/2 > gap and base**2 > 4*x*x
        coeff = 2/(base+(base**2-4*x*x).sqrt())
        loss = (1-(1-x/gap)**3)/x
        assert loss-12*coeff**3*x**5/gap**3 > floor
    for cap, endpoints in [(Fraction('0.012158'), ('0.008554', '0.460617')),
                           (Fraction('0.036880'), ('0.027', '0.442647'))]:
        for endpoint in endpoints:
            y = Fraction(endpoint)**2
            assert -1819*y*y+(400-1146*cap)*y-191*cap*cap > 0
    print('Rim deficit square sums > 1.03 or 1.135 sigma. Cover margins: 13/4, 7/4, 1/20.')
    print('Procrustes exclusions to 0.442647 and 0.460617, rational endpoints.')


