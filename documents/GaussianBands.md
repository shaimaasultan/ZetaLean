# When the alternating Gaussian integral forces gamma reality

**Result.** In the open critical strip, for $|\Im s|\le26.5$, vanishing of the alternating integral in [GaussianGamma](GaussianGamma.md) implies

$$\Im[\Gamma(s)\Gamma(1-s)]=0,\qquad |T(s)|=|T(1-s)|.$$

This is a bounded computer-assisted proof using the paper's kernel. It requires no supplied zero locations. The all-height assertion remains open.

## What the mirrors give at every height

Let $\Delta(n,x)=8n^2x^2/(n^2+x^2)^2$. Each reflection preserves it. Test all positive integer powers $k$ as well as the original cell. Set

$$S_k(x)=\sum_{n\ge1}(-1)^{n-1}\Delta(n,x)^k,\quad
I_k(s)=\int_0^\infty [S_k(2x)-S_k(x)]x^{-1-s}dx.$$

For $0<\Re s<1$, scaling $x=nu$ in each cell and using diagonal symmetry $u\mapsto1/u$ gives

$$I_k(s)=(2^s-1)\eta(s)M_k(s),\qquad
M_k(s)=\int_0^\infty\Delta(1,u)^k u^{s-1}du
=\frac{8^k\Gamma(k+s/2)\Gamma(k-s/2)}{2\Gamma(2k)}.$$

For the interchange, the alternating partial sums are bounded by twice the maximum term because the terms increase then decrease as functions of $n$. The bound is $O_k(x^{2k})$ near zero and $O_k(1)$ at infinity. This justifies dominated convergence. The last equality follows from the beta integral after $y=u^2$.

Gamma recurrence yields

$$I_{k+1}(s)=\frac{8(k^2-s^2/4)}{2k(2k+1)} I_k(s).$$

The multiplier never vanishes in the strip. Thus all these mirror moments vanish together. Even allowing different weights on the regions $x<n$ and $x>n$ only replaces the cell moment by the corresponding incomplete integral, since $x=nu$ gives the same factor $n^{-s}$ on each region. Each restricted sequence is monotone on its support with a single cutoff, giving the same dominated-convergence argument. These extra equations do not supply an independent condition on the phase.

## A count that forces reality

Use the exact equations $I_1(s)=2sD(1-s)$ and $M_1(2s)=4s\Gamma(s)\Gamma(1-s)$ from [GaussianGamma](GaussianGamma.md). In the strip $I_1(s)=0$ is equivalent to $\zeta(s)=0$. At such a point the functional equation and real kernel imply $D(s)=D(1-\bar s)=0$. The two points have the same height. If the strip at that height contains at most one distinct zero of $D$, then $s=1-\bar s$. Hence $\Gamma(1-s)=\overline{\Gamma(s)}$ and the product is strictly positive. This argument also gives the tail equality by [GammaLock](GammaLock.md).

The following check establishes the needed uniqueness throughout the stated range. For each integer $t=0,\ldots,26$ use the rectangle

$$-0.05\le\Re s\le1.05,\qquad |\Im s-t|\le0.5.$$

Its boundary is zero-free for $D$ by the checks below. Since the Mellin integral for $D$ is holomorphic on $\Re s>-1$, winding counts zeros with multiplicity. The output is

| Center height | Count for $D$ | Forced by the elementary factors | Zeta zeros in the strip |
|---|---:|---:|---:|
| 9, 18 | 2 each | 2 each | 0 |
| 14, 21, 25 | 1 each | 0 | 1 each |
| All other tested centers | 0 | 0 | 0 |

Indeed $D(s)=(2^{1-s}-1)(1-2^s)H(1-s)\zeta(1-s)$. The nonzero dyadic heights $2\pi j/\log 2$ at real parts 0 and 1 give two zeros in each of the bands centered at 9 and 18. To locate them use $3.14<\pi<3.142$ and $0.69<\log 2<0.70$ (the latter follows by expanding $2\operatorname{arctanh}(1/3)$). There are no other such heights up to 26.5. At 0 and 1 the apparent zeros cancel poles, and the positive real integral is nonzero. Outside the strip in these rectangles, the functional equation and the zero-free half-plane $\Re s\ge1$ exclude any additional zeta zeros. Conjugation covers negative heights.

## Reproducible contour calculation

Run `python -B script/check_gaussian_bands.py` from the Lean project. The [checker](../script/check_gaussian_bands.py) imports the integer interval operations from [check_alternating_lock.py](../script/check_alternating_lock.py). It evaluates the cotangent expression for $D$ equivalent to the Gaussian integral. No numerical zeta or gamma evaluation is used.

Write $s=1/2+it+z$. On $|z|\le1$ use

$$P(z)=\frac1{24}\sum_{j=-4320}^{120}
e^{(1/2+it+z)j/24}K(e^{j/24}),\qquad
K(x)=\frac{\pi\tanh(\pi x/2)}{\cosh(\pi x)}.$$

The bounds from [AlternatingLock §2](AlternatingLock.md) on log-coordinate contours of imaginary part $\pm1$ apply unchanged with $|\Im s|\le27$. Periodizing with step $1/24$ gives total alias error at most $8000e^{27}/(e^{48\pi}-1)$, by shifting the nonzero Fourier modes. The omitted left tail is at most $2000e^{-90}$ and the right tail at most $100\int_{e^5}^\infty x e^{-1.5x}dx$. Hence $|D(s)-P(z)|<10^{-33}$ on that disk and $|P|<5000$. By Cauchy's estimate, the omitted degrees after 220 cost at most $20000(3/4)^{221}$ on $|z|\le3/4$.

Each of the 4441 complex weights at $z=0$ is enclosed componentwise with width at most $10^{-88}$, verified by integer comparisons using the same exponential and trigonometric series as the earlier check. The angle is built by doubling $t/48$ and using integer powers. The lower endpoints generate Taylor coefficients by repeated multiplication by $(j/24)/m$ at step $m$, rounded down with error at most $10^{-100}$ per component. On $|z|\le3/4$ each rounding at step $m$ propagates by at most $(3/4)^m e^{135}$, since $|j/24|\le180$ and $m!/(m+l)!\le1/l!$. Thus the polynomial error including all initial and recurrence rounding is bounded by

$$2\cdot4441(10^{-88}+4\cdot10^{-100})e^{135}.$$

Including truncation and quadrature, the total error is less than $10^{-22}$. Each rectangle fits inside $|z|<3/4$. The polynomial derivative bound used for subdivision is $\sum_{m=1}^{220}m(|\Re p_m|+|\Im p_m|)(3/4)^{m-1}$, rounded upward. Complex Horner evaluation at vertices costs less than $100\cdot10^{-100}$ by the geometric series bound. An edge is accepted only if one coordinate at its start exceeds in absolute value the derivative bound times edge length plus both error allowances. Then the exact image of the edge and the computed straight chord stay in the same open coordinate half-plane. Straight-line deformation preserves winding, which the code counts by signed crossings of the positive real ray.

## Scope

[GaussianBands.lean](../lean/GaussianBands.lean) checks the gamma recurrence step and the implication from horizontal uniqueness and conjugation. The integral analysis and contour counts are outside Lean. For arbitrary heights the missing claim is exclusion of distinct reflected zeros at one height. This is equivalent to RH in the open strip. The calculation for higher moments explains why adding more powers of the same Gaussian cell alone cannot resolve it.
