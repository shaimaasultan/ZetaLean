# Alternating cancellation on a horizontal band

**Result.** In $0<\Re s<1$, $14.115\le\Im s\le14.155$, there is exactly one zeta zero counted with multiplicity. At this zero

$$|T(\rho)|=|T(1-\rho)|,\qquad \Im[\Gamma(\rho)\Gamma(1-\rho)]=0.$$

Conjugation gives the negative band too. This is a local computer-assisted proof using the alternating cotangent lattice. It establishes no new record for verified zero heights. The aim is to check whether the proposed mechanism can force exact balance without an input zero list. The all-height claim remains open.

## 1. Keep the canceled part of the kernel

In [GammaLock](GammaLock.md), $T$ is the transform of the tail $E=k_1-B$. Here we also use the part $B$ that cancels at zeta zeros. With $w=\pi x$,

$$B(x)=1/x-\pi/\sinh w,\qquad
K(x)=2B(2x)-B(x)=\frac{\pi}{\sinh w}(1-1/\cosh w)>0.$$

The factor 2 removes the slow $1/x$ tail. This uses the same two scales as the cotangent half-angle identity and adds no damping factor. Write

$$D(s)=\int_0^\infty x^{s-1}K(x)\,dx
=(2^{1-s}-1)H(1-s)\eta(1-s),\qquad H(s)=\pi/\sin(\pi s/2).$$

The equality follows from the alternating lattice integral by substitution in $0<\Re s<1$. The integral continues to $\Re s>-1$ since $K(x)=O(x)$ at zero and decays exponentially at infinity. In the open strip the two elementary factors and the multiplier $1-2^s$ of $\zeta(1-s)$ are nonzero. The functional equation therefore gives exactly the zeta zeros with their multiplicities.

Set $c=1/2+it$. A zero off the line implies **both** $D(c+v)=D(c-v)=0$ for $v=|\Re\rho-1/2|\in(0,1/2)$, by reflection and reality of $K$. Thus it suffices to exclude zero for

$$Q(v,t)=\frac{D(c+v)-D(c-v)}{2v}
=\int_{\mathbb R} e^{u/2}K(e^u)e^{itu}\frac{\sinh(vu)}v\,du.$$

The division is by the proposed horizontal displacement. It never divides by zeta. In this band we prove $\Re Q>10^{-9}$ uniformly. Once $v=0$ is forced, [GammaLock.lean](../lean/GammaLock.lean) gives the two conclusions above. The earlier formula for the extra half-shift $U=\tan(\pi(s-1/2)/2)$ then gives $\Re U=0$. The logarithmic increment coefficient in [FoldSlope](FoldSlope.md) vanishes for this band.

## 2. Uniform bounds for the integral

Let $c_0=1/2+14.135i$, $|z|\le1$, and $f_z(u)=\exp((c_0+z)u)K(e^u)$. Approximate $D(c_0+z)$ by

$$P(z)=\frac1{16}\sum_{j=-2880}^{80} f_z(j/16).$$

We give bounds for the entire disk, including $z$ with nonzero imaginary part. For $u=r+iy$, $|y|\le1$, we have $\Re w\ge |w|/2$, $w=\pi e^u$, and $K(e^u)=\pi\tanh(w/2)/\cosh w$. No pole is crossed. Useful loose bounds are

$$|K(e^u)|\le
\begin{cases}
1000e^r & r\le0,\\
100e^{-1.5 e^r} & r\ge0 .
\end{cases}$$

For $|w|\le1/2$ use $|\cosh w|\ge\cos(1/2)$ and $|\sinh(w/2)|\le |w|$. For $|w|\ge1/2$ use $|\sinh w|,|\cosh w|\ge\sinh(\Re w)$ in the first expression for $K$, with $\Re w\ge1/4$. For $r\ge0$ use $\sinh a\ge e^a/3$ for $a\ge1.5$. These give the stated constants.

On $y=0$ the integral of $|f_z|$ is below 4000, using $e^{r/2}$ on the left and $\int_1^\infty x^{1/2}e^{-1.5x}dx<1$ on the right. On $y=\pm1$ it is below $4000e^{16}$. For the infinite trapezoidal sum, periodize $f_z$ with period $1/16$. Its Fourier coefficients multiplied by the period are the integrals against $e^{-32\pi i n u}$. Shifting to $y=-\operatorname{sign} n$ bounds their absolute values by $4000e^{16-32\pi|n|}$ for $n\ne0$. The uniform tails justify the periodization and the absolute Fourier sum at zero. The total alias error is below $8000e^{16}/(e^{32\pi}-1)$.

The omitted left grid tail is at most $2000e^{-90}$ by comparison with the integral. The right tail is below $100\int_{e^5}^\infty x e^{-1.5x}dx$ by monotonicity. Consequently

$$\sup_{|z|\le1}|D(c_0+z)-P(z)|<10^{-28},\qquad \sup_{|z|\le1}|P(z)|<5000.$$

## 3. Integer interval check and existence

Run `python script/check_alternating_lock.py` in this directory. The [checker](../script/check_alternating_lock.py) computes enclosures of $p_k=[z^k]P$ through degree 56, using the summands at $z=0$ multiplied by $(j/16)^k/k!$. All endpoints are integers in units of $10^{-100}$ rounded outward. It uses Machin's identity for $\pi$ with the alternating arctangent remainder, and degree 80 Taylor series at arguments of magnitude at most one with error at most $3/81!$. Angle doubling and powers implement the grid. The kernel uses $r=e^{-w}$ and $2\pi r(1-r)/((1+r)(1+r^2))$.

For $|\delta|=|t-14.135|\le0.02$ the divided difference of $z^k$ at $i\delta\pm v$ is real for odd $k$ and imaginary for even $k$. Its modulus is bounded by

$$b_k=0.52^k-(-0.48)^k$$

by summing the odd powers of $v$ in the binomial expansion after division, and setting $v=1/2$, $|\delta|=0.02$ in the absolute majorant. This remains valid as $v$ tends to zero. The checker obtains

* $\Re p_1\ge5171\cdot10^{-12}$.
* The sum for $2\le k\le56$ of $b_k$ times $|\Re p_k|$ for odd $k$ or $|\Im p_k|$ for even $k$ is at most $2503\cdot10^{-12}$.

By Cauchy's estimate on the unit disk, errors from replacing $D$ by $P$ and truncating $P$ cost at most $10^6\cdot10^{-28}+40000(0.52)^{57}$ after division, since $b_k\le2(0.52)^k$. The resulting lower bound for $\Re Q$ exceeds $10^{-9}$. This covers all horizontal displacements in the band.

Finally on $|z|=1/50$, the checker subtracts from $\Re p_1/50$ the sum of $(|\Re p_k|+|\Im p_k|)/50^k$ for $0\le k\le56$, $k\ne1$, and errors $10^{-28}+40000/50^{57}$. The margin exceeds $10^{-11}$. Rouché's theorem applied to $p_1z$ gives one simple zero of $D$ inside the disk, with none on the boundary. By the horizontal exclusion any other zero in the band would be on the line and hence in the closed disk. This proves the stated count without presupposing a zero in the band.

## 4. Scope and the remaining question

Positivity of $K$ alone cannot give this same sign at all heights. For fixed $v>0$ the rapidly decreasing smooth function $e^{u/2}K(e^u)\sinh(vu)/v$ vanishes at zero. Fourier inversion gives $\int_{\mathbb R}\Re Q(v,t)\,dt=0$. The positive band therefore forces a negative part elsewhere. The all-height problem is to exclude simultaneous vanishing of $Q$ and the even average $(D(c+v)+D(c-v))/2$ for $v>0$. At a sign change of one real projection, the other components still matter.

[AlternatingLock.lean](../lean/AlternatingLock.lean) verifies the scale identity, positivity, both cancellations and the deduction from a strict sign certificate. It also checks scalar bounds for testing both components. The integration, interval calculations and use of Rouché's theorem are outside Lean.
