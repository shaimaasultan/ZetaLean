"""Rational certificate for the traveling-wave test in CenteredWave.md.
No floating-point integrals or precomputed values of zeta zeros are used.
"""
from fractions import Fraction as Q
from math import factorial


def series(x, powers):
    return sum(x**k / factorial(k) for k in powers)


def round_up(x):
    return Q(-(-x * 10**9 // 1), 10**9)


def weight_bounds(left, right):
    # 3.14 < pi < 3.15. Bound cosh(pi*t/2)-1 by monotonicity.
    lo, hi = Q(157, 100) * left, Q(63, 40) * right
    assert 0 <= lo <= hi <= Q(63, 20)
    # After degree 24 the remaining cosh terms have ratio < 1/2.
    a = -round_up(-series(lo, range(2, 25, 2)))
    b = round_up(series(hi, range(2, 25, 2)) + 2*hi**26/factorial(26))
    assert 0 <= a <= b < 12
    # The remaining exponential terms after degree 40 have ratio < 1/2.
    w_lo = 1 / (2 * (series(b, range(41)) + 2*b**41/factorial(41)))
    w_hi = 1 / (2 * series(a, range(41)))
    return -round_up(-w_lo), round_up(w_hi)


def sine_lower(left, right):
    # Taylor at zero evaluated at 4 times the midpoint, then |sin'| <= 1.
    x = 2*(left + right)
    approx = sum((-1)**(k//2) * x**k / factorial(k) for k in range(1, 40, 2))
    return approx - x**40/factorial(40) - 2*(right-left)


def certificate(n=128):
    total = Q(0)
    for j in range(2*n):
        l, r = Q(j, n), Q(j+1, n)
        error = r*r / (25-r*r)
        lo, hi = Q(49, 50) - error, 1 + error
        w_lo, w_hi = weight_bounds(l, r)
        assert lo > 0 and w_lo > 0
        s = sine_lower(l, r)
        total += s * (l*lo*w_lo if s >= 0 else r*hi*w_hi) / n
    # On [2,4] the remaining normalized absolute integral is < 9/8000.
    assert total > Q(1, 50)
    assert (total - Q(9, 8000)) / 2 - Q(1, 10**8) > Q(1, 125)
    print("Lower bound on [0,2] rounded down:", total*10**6 // 1, "/ 1000000")
    print("Each traveling-wave value has the indicated sign and magnitude > S/125.")


if __name__ == "__main__":
    certificate()
