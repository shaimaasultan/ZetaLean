# The Gaussian mirrors, cotangent pair and gamma reflection

## 1. One point on the Gaussian grid

Take $z=a+ib\ne0$, $N=a^2+b^2$, $\theta=\arg z$ and **define the real angular coordinate** $u=2\theta/\pi$. The first quadrant maps to $0<u<1$. Swapping $a,b$ there takes $u$ to $1-u$. All four mirrors take $u$ to $k-u$ modulo 4 for $k=0,1,2,3$.

For $ab\ne0$ the half-angle cotangents are

$$\cot(\pi u/2)=a/b,\qquad \cot(\pi(1-u)/2)=b/a.$$

Their product is one. Their sum gives the gamma reflection value

$$G(u)=\Gamma(u)\Gamma(1-u)
=\frac{\pi}{2}\left(\frac ab+\frac ba\right)=\frac{\pi N}{2ab}.$$

Use the full-angle pair $C(u)=\cot(\pi u)\cot(\pi(1-u))$. Since $\sin(\pi u)=2ab/N$ and $\cos(\pi u)=(a^2-b^2)/N$,

$$C(u)=-\frac{(a^2-b^2)^2}{4a^2b^2},\qquad G(u)^2=\pi^2(1-C(u)).$$

In particular for a split Gaussian prime $N=p$ the gamma product is $\pi p/(2ab)$. At $2+i$ the values are $5\pi/4$ and $-9/16$ respectively. A reflection across an axis changes the sign of $G$ and a diagonal reflection preserves it. Their common invariant is

$$\boxed{\Delta(a,b)=1-\Re\frac{(a+ib)^4}{N^2}
=\frac{8a^2b^2}{N^2}=\frac2{1-C(u)}=\frac{2\pi^2}{G(u)^2}.}$$

On the axes use the rational expression, which gives zero by continuity. On the diagonals $\Delta=2$ and $|G|=\pi$. For $n+i$ this is exactly the [fourth harmonic](GaussianFold.md) determined by the Gaussian factors of $n^2+1$. No primality assumption is needed for the identities.

## 2. A direct integral for the complex gamma product

To keep the actual spectral variable $s$ distinct from $u$, extend the same rational expression to positive real heights $x$. This interpolation agrees with the Gaussian grid at integer heights. Define

$$M(s)=\int_0^\infty \Delta(1,x)x^{s-1}\,dx,\qquad -2<\Re s<2.$$

Substitute $y=x^2$ to obtain the beta integral

$$M(s)=4\int_0^\infty\frac{y^{s/2}}{(1+y)^2}\,dy
=4\Gamma(1+s/2)\Gamma(1-s/2).$$

Write $H(s)=\Gamma(s/2)\Gamma(1-s/2)$. Gamma recurrence gives, in $0<\Re s<1$,

$$\boxed{\frac{M(s)}{2s}=H(s),\qquad
\frac{M(2s)}{4s}=\Gamma(s)\Gamma(1-s)=G(s).}$$

Thus the complex gamma product is a weighted integral of the same geometric quantity. The diagonal mirror $\Delta(1,x)=\Delta(1,1/x)$ gives $M(-s)=M(s)$. It does not force $M(2s)/(4s)$ to be real. For example $G(1/4+i)$ is nonreal by the sine reflection formula.

## 3. Recovering the actual alternating cotangent lattice

Use $k_n(x)=2x/(x^2+n^2)$ and the [paper's alternating sum](GammaLock.md) $B(x)=\sum_{n\ge1}(-1)^{n-1}k_n(x)=1/x-\pi/\sinh(\pi x)$. Direct differentiation gives

$$\Delta(n,x)=2x\frac{d}{dx}[x k_n(x)].$$

Consequently with $S(x)=\sum_{n\ge1}(-1)^{n-1}\Delta(n,x)$ and $K(x)=2B(2x)-B(x)$,

$$S(x)=2x[xB(x)]',\qquad
S(2x)-S(x)=2x[xK(x)]'.$$

The differentiated series converge uniformly on compact positive intervals by comparison with $\sum n^{-2}$. Since $K(x)=O(x)$ near zero and decays exponentially at infinity, integration by parts gives, for $0<\Re w<2$,

$$\int_0^\infty [S(2x)-S(x)]x^{-1-w}dx
=2w\int_0^\infty K(x)x^{-w}dx=2wD(1-w).$$

Substitution into the [corrected transform](ShiftTest.md) yields the direct Gaussian representation

$$\boxed{F(w)=\frac{w-1}{2w(1-2^{1-w})}
\int_0^\infty [S(2x)-S(x)]x^{-1-w}dx.}$$

At $1-2^{1-w}=0$ use the analytic continuation of the full expression. The half-shift kernel multiplier $D(1/2-w)$ in [HalfTransfer](HalfTransfer.md) is obtained in the preceding integral identity by replacing $w$ by $w+1/2$, valid for $1/2<\Re w<1$.

## 4. Which statement remains at an actual zero?

At a nontrivial zero $\rho$, [GammaLock](GammaLock.md) identifies the two tail transforms with $H(1-\rho)$ and $H(\rho)$. Hence the desired equality becomes

$$\left|\frac{M(1-\rho)}{1-\rho}\right|
=\left|\frac{M(\rho)}{\rho}\right|.$$

The zero condition gives the vanishing of the alternating integral in section 3 at $w=\rho$. Showing that it forces this equality of the two single-cell moments is still open. The real angle $u$ in section 1 cannot be substituted for the complex zero $\rho$.

[GaussianGamma.lean](../lean/GaussianGamma.lean) checks the four mirrors, polar identities, gamma and cotangent calculation, rational differentiated cell, gamma recurrence and tail values. The beta integration, summation and integration by parts above are written proofs.
