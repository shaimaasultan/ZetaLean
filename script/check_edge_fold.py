"""Exact polynomial quadrature between prime-power knots, with floating-point sums."""
import math
import numpy as np
from check_edge_correlation import measure, powers


def profile(data, h, n):
    x, w = data
    lo, hi = np.searchsorted(x, [(n-1)*h, (n+3)*h])
    z, w = x[lo:hi]/h-n, w[lo:hi]/h
    a = math.exp(h/2)

    def value(t):
        return w*(a*np.maximum(0,1-abs(t))-np.maximum(0,1-abs(t+1)))

    # Every atom has at most one interior knot, at the fractional part of z.
    r = z-np.floor(z)
    y0, yk, y1 = value(-z), value(r-z), value(1-z)
    diag = np.sum(r*(y0*y0+y0*yk+yk*yk)+(1-r)*(yk*yk+yk*y1+y1*y1))/3
    slope = w*np.select([z>2, z>1, z>0], [0, -1, a+1], default=-a)
    jump = w*np.select([z>=2, z>=1, z>=0], [-1, a+2, -2*a-1], default=a)
    idx = np.argsort(r)
    grid = np.r_[0.,r[idx],1.]
    deriv = slope.sum()+np.r_[0.,np.cumsum(jump[idx])]
    y = y0.sum()+np.r_[0.,np.cumsum(np.diff(grid)*deriv)]
    np.testing.assert_allclose(y[-1],y1.sum(),atol=1e-7)
    return grid,y,diag


def square(grid,y):
    return np.dot(np.diff(grid),y[:-1]**2+y[:-1]*y[1:]+y[1:]**2)/3


def test(last=92):
    h = 1/(2*math.pi)
    q = math.exp(-2*h)
    data = powers(math.ceil(math.exp((last+3)*h)))
    cells = {}
    rows = []
    for j in range(1,last+1):
        cells[j] = profile(data,h,j)
        x,y,d = cells[j]
        e = square(x,y)
        if j<=52:
            check = measure(data,h,j)
            np.testing.assert_allclose([d,e-d,e],np.array(check)[[0,3,4]],atol=1e-7)
        if j<=4:
            continue
        n = j-4
        t,v,old = cells.pop(n)
        grid = np.union1d(t,x)
        prev = np.interp(grid,t,v)
        nxt = np.interp(grid,x,y)
        u = (nxt-q*prev)/(1-q)
        raw = (1-q)*square(grid,u)
        loss = q*(1-q)*square(grid,prev-u)
        slack = d-q*old-raw+loss
        signed = e-d
        np.testing.assert_allclose(signed,q*(square(t,v)-old)-slack,atol=1e-7)
        rows.append((n,signed,d-q*old,raw,loss,slack))
    print("n C[n+4] diagonal_increment input_cost loss slack")
    for row in rows:
        if row[0]%20==0 or row[-1]<0:
            print(row[0],*(f"{v:.6f}" for v in row[1:]))
    print("positive signed differences at n+4:",[r[0]+4 for r in rows if r[1]>1e-8])
    print("negative slack at n:",[r[0] for r in rows if r[-1]<-1e-8])
    paired = [q*r[-1]+s[-1] for r,s in zip(rows,rows[4:])]
    print("two-step surplus, minimum and start:",min(paired),1+int(np.argmin(paired)))
    print("minimum slack from n=8:",min(r[-1] for r in rows[7:]))
    print("negative slack if loss discarded:",sum(r[2]-r[3]<-1e-8 for r in rows))


if __name__ == "__main__":
    test()
