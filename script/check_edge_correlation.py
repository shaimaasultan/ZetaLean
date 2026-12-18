"""Signed edge cell Gram matrix, using two-point Gauss on each linear piece."""
import math
import numpy as np
from check_full_powers import powers


def measure(data, h, n):
    logs, weights = data
    mask = (logs > h*(n-1)) & (logs < h*(n+3))
    x, w = logs[mask], weights[mask]
    base = np.rint(np.exp(w*np.exp(x/2))).astype(int)
    knots = np.unique(np.clip(np.r_[0., 1., *(x/h-n+j for j in (-2,-1,0,1))], 0., 1.))
    half = np.diff(knots)/2
    mid = knots[:-1]+half
    r = np.r_[mid-half/math.sqrt(3), mid+half/math.sqrt(3)]
    u = h*(n+r[:,None])-x
    values = w*(math.exp(h/2)*np.maximum(0,h-abs(u))-np.maximum(0,h-abs(u+h)))/h**2
    quadrature = np.r_[half,half]
    gram = values.T @ (quadrature[:,None]*values)
    diagonal = np.trace(gram)
    np.fill_diagonal(gram,0.)
    gap = abs(x[:,None]-x)
    np.testing.assert_allclose(gram[base[:,None]==base],0.,atol=1e-11)
    np.testing.assert_allclose(gram[gap>=3*h],0.,atol=1e-11)
    assert (gram[gap>=2*h] <= 1e-11).all()
    near = gram[gap<2*h].sum()
    credit = -gram[gap>=2*h].sum()
    energy = quadrature @ values.sum(axis=1)**2
    np.testing.assert_allclose(energy,diagonal+near-credit,atol=1e-8)
    return diagonal,near,credit,near-credit,energy


if __name__ == "__main__":
    h = 1/(2*math.pi)
    data = powers(math.ceil(math.exp(55*h)))
    print("n diagonal inner outer_credit signed energy")
    for n in range(1,53):
        result = measure(data,h,n)
        if n%10==0 or result[3]>0:
            print(n,*(f"{v:.7f}" for v in result))
