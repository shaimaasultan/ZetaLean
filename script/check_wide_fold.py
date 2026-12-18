"""Wide edge test at h=pi/2. Keep all repeated powers of the same prime."""
import math
import numpy as np
from check_edge_fold import profile, square, powers


def grouped_correction(h,n):
    # Only bases p < exp(3h) can overlap. Generate those powers independently.
    result = 0.
    for p in range(2,math.ceil(math.exp(3*h))):
        if any(p%k==0 for k in range(2,math.isqrt(p)+1)):
            continue
        y = math.log(p)
        v = np.arange(1,1+int((n+3)*h/y))*y
        v = v[v>(n-1)*h]
        if len(v)<2:
            continue
        t,w,d = profile((v,y*np.exp(-v/2)),h,n)
        result += square(t,w)-d
    return result


def direct(data,h,n):
    # Independent Gram check on the smaller windows.
    x,w = data
    lo,hi = np.searchsorted(x,[(n-1)*h,(n+3)*h])
    x,w = x[lo:hi],w[lo:hi]
    base = np.rint(np.exp(w*np.exp(x/2))).astype(int)
    knots = np.unique(np.clip(np.r_[0.,1.,*(x/h-n+j for j in (-2,-1,0,1))],0.,1.))
    half = np.diff(knots)/2
    mid = knots[:-1]+half
    u = h*(n+np.r_[mid-half/math.sqrt(3),mid+half/math.sqrt(3)][:,None])-x
    v = w*(math.exp(h/2)*np.maximum(0,h-abs(u))-np.maximum(0,h-abs(u+h)))/h**2
    gram = v.T @ (np.r_[half,half][:,None]*v)
    same = base[:,None]==base
    return np.trace(gram),gram[same].sum(),gram[~same].sum()


def test(last=9):
    h = math.pi/2
    q = math.exp(-2*h)
    r = math.exp(-h)
    halves = {}
    data = powers(math.ceil(math.exp((last+3)*h)))
    print("h",h,"q",q,"r",r)
    print("n diagonal shared grouped edge_energy distinct S[n-4] paired[n-8]")
    cells,slacks,signed = {},{},{}
    for n in range(last+1):
        x,y,d = profile(data,h,n)
        e = square(x,y)
        shared = grouped_correction(h,n)
        g = d+shared
        signed[n] = e-g
        if n<=3:
            np.testing.assert_allclose([d,g,signed[n]],direct(data,h,n),atol=1e-8)
        cells[n] = x,y,g
        line = [d,shared,g,e,signed[n]]
        if n>=2:
            halves[n-2] = r*signed[n-2]-signed[n]
        if n>=4:
            t,v,old = cells.pop(n-4)
            grid = np.union1d(t,x)
            prev = np.interp(grid,t,v)
            nxt = np.interp(grid,x,y)
            u = (nxt-q*prev)/(1-q)
            cost = (1-q)*(square(grid,u)-q*square(grid,prev-u))
            s = g-q*old-cost
            slacks[n-4] = s
            np.testing.assert_allclose(s,q*signed[n-4]-signed[n],atol=1e-8)
            np.testing.assert_allclose(s,r*halves[n-4]+halves[n-2],atol=1e-8)
            line.append(s)
        if n>=8:
            paired = q*slacks[n-8]+slacks[n-4]
            np.testing.assert_allclose(paired,q*q*signed[n-8]-signed[n],atol=1e-8)
            folded = sum(r**(3-j)*halves[n-8+2*j] for j in range(4))
            np.testing.assert_allclose(paired,folded,atol=1e-8)
            line.append(paired)
        print(n,*(f"{z:.8f}" for z in line),flush=True)

    print("n H[n] C[n]+C[n+2] C[n]-C[n+2]")
    for n,half in halves.items():
        print(n,*(f"{z:.8f}" for z in (half,signed[n]+signed[n+2],signed[n]-signed[n+2])))


if __name__ == "__main__":
    test()
