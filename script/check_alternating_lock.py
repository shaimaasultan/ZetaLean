"""Integer interval certificate for the shifted cotangent integral.
See AlternatingLock.md for the analytic error and divided difference.
No calls to zeta, floating point special functions, or zero tables.
"""
from math import factorial

S = 10**100
N = 56


class I:
    def __init__(self, a, b=None):
        self.lo, self.hi = a, a if b is None else b

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        return I(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        a, b, c, d = self.lo, self.hi, other.lo, other.hi
        p = (a*c, a*d, b*c, b*d)
        return I(min(p)//S, -(-max(p)//S))

    def __truediv__(self, other):
        assert other.lo > 0
        return self * I(S*S//other.hi, -(-S*S//other.lo))

    def over(self, n):
        assert n > 0
        return I(self.lo//n, -(-self.hi//n))

    def size(self):
        return I(max(abs(self.lo), abs(self.hi)))


one = I(S)
err = I(-1, 1)


def atan_inv(n):
    # Alternating remainder below one unit of the fixed scale.
    assert n**161 > S
    return sum((I((-1)**k*S).over((2*k+1)*n**(2*k+1))
                for k in range(80)), I(0)) + err


pi = I(16*S)*atan_inv(5) - I(4*S)*atan_inv(239)


def series(x, start=0, step=1):
    # exp (step 1), cosine or sine (step 2), through degree 80.
    assert x.size().hi <= S and factorial(81) > 3*S
    term = one if start == 0 else x
    total = term
    factor = x if step == 1 else -(x*x)
    for k in range(start+step, 81, step):
        term = (term*factor).over(k if step == 1 else k*(k-1))
        total = total + term
    return total + err


def coefficients():
    angle = I(14135*S).over(16000)
    co, si = series(angle, 0, 2), series(angle, 1, 2)
    powers = [(co, si)]
    for _ in range(11):
        c, s = powers[-1]
        powers.append((c*c-s*s, c*s+s*c))
    re = [I(0) for _ in range(N+1)]
    im = [I(0) for _ in range(N+1)]
    for sign, count in [(-1, 180*16), (1, 5*16)]:
        step = series(I(sign*S).over(32))
        root = one
        for j in range(count+1):
            if j or sign == 1:
                c, s = one, I(0)
                for bit, (ca, sa) in enumerate(powers):
                    if j & (1 << bit):
                        c, s = c*ca-s*sa, s*ca+c*sa
                if sign < 0:
                    s = -s
                u = I(sign*j*S).over(16)
                w = pi*root*root
                r = series((-w).over(1024))
                for _ in range(10):
                    r = r*r
                kernel = (I(2*S)*pi*r*(one-r))/((one+r)*(one+r*r))
                term = (root*kernel).over(16)
                for k in range(N+1):
                    re[k] = re[k] + term*c
                    im[k] = im[k] + term*s
                    term = (term*u).over(k+1)
            root = root*step
    return re, im


def certify():
    re, im = coefficients()
    # Real part of the divided difference uses Re a_k for odd k,
    # Im a_k for even k. Bound each k >= 2 by the binomial envelope.
    cost = I(0)
    for k in range(2, N+1):
        envelope = I((52**k - (-48)**k)*S).over(100**k)
        cost = cost + (re[k] if k % 2 else im[k]).size()*envelope
    # Uniform analytic error on the unit circle and omitted Taylor terms.
    truncation = I(10**6*S).over(10**28) + I(40000*S*52**57).over(100**57)
    lower = re[1] - cost - truncation
    print("First coefficient lower bound in 1e-12 units:", re[1].lo*10**12//S)
    print("Higher term cost upper bound in 1e-12 units:", -(-cost.hi*10**12//S))
    print("Divided difference lower bound in 1e-12 units:", lower.lo*10**12//S)
    assert lower.lo*10**9 > S
    # On radius 1/50 compare the whole transform with the linear term.
    rest = sum(((re[k].size()+im[k].size()).over(50**k)
                for k in range(N+1) if k != 1), I(0))
    rest = rest + I(S).over(10**28) + I(40000*S).over(50**57)
    margin = re[1].over(50) - rest
    print("Rouche margin lower bound in 1e-12 units:", margin.lo*10**12//S)
    assert margin.lo*10**11 > S


if __name__ == "__main__":
    certify()
