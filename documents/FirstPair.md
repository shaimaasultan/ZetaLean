# Does the companion lock pass to the actual remainder?

## The answer at the first reflected pair

Keep the [cotangent normalization](CotangentPhase.md), $a=r=1/8$, $b=4\pi a=\pi/2$, and $x_n=1/2+4n$. Write $z=s-1/2$,

$$W(s)=-\tfrac12 e^{1-\cos(bz)},\qquad H(s)=W'(s)=b\sin(bz)W(s).$$

Use the completed function $\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2$, $L=\xi'/\xi$, and the same upward left contour $c=-1/6$ as in the previous construction,

$$R(x)=\frac1{2\pi i}\int_{(c)} L(s)H(s)e^{isx}\,ds.$$

Then $H(9/2)=H(-7/2)=0$, but

$$
\boxed{\Re R(-7/2)-\Re R(9/2)>1/(4\cdot10^9),\quad
\Im R(9/2)-\Im R(-7/2)>1/(4\cdot10^9).}
$$

This is a written proof using explicit inequalities. It does not require a zero table, numerical quadrature, an assumption about RH, or the earlier large-node argument. The conclusion applies to this specified spectral normalization and remainder. The paper's printed Fourier quotient is a different weight and loses its zero residues as explained in [K2](K1_K2.md).

## 1. The exact connection

For any absolutely converging pair of integrals, subtraction gives

$$
\frac{R(1/2+u)-R(1/2-u)}2
=\frac1{2\pi i}\int_{(c)} L(s)H(s)\,i e^{is/2}\sin(su)\,ds .
$$

The [Lean projection identity](../lean/FirstPair.lean) uses a real parametrization of the line. The required quantity is a weighted sine integral over the entire contour. The factor $H(1/2+u)$ does not appear outside it. In this example we can prove that both components of this integral survive at $u=4$.

## 2. Bounds for the actual completed logarithmic derivative

We give details to avoid relying on the observed locations of the first zeros. With $\psi(y)=\sum_{n\ge1}e^{-\pi n^2 y}$,

$$2\xi(s)=1+s(s-1)J(s),\qquad
J(s)=\int_1^\infty\psi(y)(y^{s/2}+y^{(1-s)/2})\,\frac{dy}{y}.$$

This is the standard theta integral for [Riemann's xi](https://dlmf.nist.gov/25.4), also underlying the repository's [heat identity](../lean/ZetaLean.lean#L3116). It follows by integrating $\psi(y)y^{s/2-1}$ first for $\Re s>1$, splitting at 1 and using $1+2\psi(y)=y^{-1/2}(1+2\psi(1/y))$ on the lower half. The integral for $J$ is entire. For $0\le\Re s\le1$, use $n^2\ge1+3(n-1)$ to get

$$|J(s)|\le 2e^{-3}/[3(1-e^{-9})]<1/29.$$

Indeed $e^3>20$ by the exponential series. For $|\Im s|\le5$ in this strip, $|s(s-1)|\le26$, so $\xi(s)\ne0$. Outside the closed strip there are no xi zeros by the Euler product and reflection. Also $L(1)=J(1)>e^{-8}/2$ by retaining the first summand on $[1,2]$.

Put $\lambda=\rho-1/2=d+i\gamma$ for each upper-half-plane zero, repeated with multiplicity, and $S=\sum_{\gamma>0}|\lambda|^{-2}$. The entire even function $\xi(1/2+z)$ has order at most one. For example the integral above bounds its maximum on $|z|\le r$ by $\exp(O((1+r)\log(2+r)))$ by comparison with a gamma integral. Hadamard factorization pairs $\lambda,-\lambda$ into $1-z^2/\lambda^2$ and evenness removes the linear exponential. Thus $S$ converges and

$$L(1/2+z)=\sum_{\gamma>0}\frac{2z}{z^2-\lambda^2}.$$

At $z=1/2$, this gives $L(1)\le(100/99)S$ because $|\lambda|^2>25$. Hence $S>1/20000$ using $e<3$. No simplicity of the zeros is used.

For $|t|\le4$, write $L(1/2+it)=i\ell(t)$. The series is real after removing $i$ by the pairing $\lambda\leftrightarrow-\bar\lambda$. With $r_\lambda=|\lambda|^2$,

$$
\Re\frac1{-t^2-\lambda^2}
=\frac{r_\lambda-2d^2-t^2}{|t^2+\lambda^2|^2}
\ge\frac{r_\lambda/4}{4r_\lambda^2}=\frac1{16r_\lambda}.
$$

Here $|d|\le1/2$, $r_\lambda>25$, and $t^2\le16$. Consequently $\ell(t)$ has the sign of $t$ away from zero and $|\ell(t)|\ge |t|S/8$.

## 3. The central segment has a definite sign

Shift just the portion $|\Im s|\le4$ of the original contour to $\Re s=1/2$. No pole is crossed by section 2. Write

$$R(x)=e^{ix/2}C(x)+E(x),\qquad
C(x)=\frac1{2\pi}\int_{-4}^4 P(t)e^{-tx}\,dt,$$

where $E$ consists of the two horizontal joins and both original infinite tails, and

$$
P(t)=L(1/2+it)H(1/2+it)
=\ell(t)\frac b2\sinh(bt)e^{1-\cosh(bt)}.
$$

Both odd factors change sign together, so $P$ is even and positive away from zero. Thus $C$ is real, even and increasing on $x\ge0$ by pairing to $\cosh(tx)$. On $1/2\le|t|\le1$, $b/2>3/4$, $|\sinh(bt)|\ge3/4$, $\cosh(bt)<\cosh 2<4$ and $e^{-3}>1/27$. Hence $|H|\ge1/48$, $|L|\ge S/16$. Taking only $[-1,-1/2]$ for positive $x$ yields

$$A=C(9/2)\ge B=C(7/2)>S/12288.$$

## 4. Explicit control of every remaining piece

Let $u=|\Im s|\ge4$. On the left line both distances $|z\pm\lambda|$ are at least $1/6$ by real parts. On the horizontal joins they exceed 1 by imaginary parts. The triangle inequality gives $|\lambda|/|z\pm\lambda|\le1+6|z|$, so

$$|L(s)|\le2|z|(1+6|z|)^2 S\le 100(u+1)^3S.$$

Throughout these pieces $|\Re z|\le2/3$ and $\cos(b\Re z)\ge1/2$. For real $|x|\le9/2$,

$$
|L(s)H(s)e^{isx}|\le
100(u+1)^3 S\,\exp(1+6.5u-e^{1.5u}/4).
$$

This uses $|\sin(bz)|\le e^{bu}$ and $\cosh(bu)\ge e^{1.5u}/2$. At $u=4$ the exponent is less than $-73$ since $e^6>400$. Its derivative is below $-100$ thereafter. As $(u+1)^3\le125 e^{u-4}$, the bound is at most $12500 S e^{-73} e^{-99(u-4)}$. Integration, including the two joins of length $2/3$ each, gives

$$
|E(x)|\le\frac{12500}{2\pi}(4/3+2/99)e^{-73} S<S/10^8.
$$

## 5. Both components fail the proposed equality

The central values are $A e^{9i/4}$ and $B e^{-7i/4}$. Both $\sin(9/4)$ and $\sin(7/4)$ exceed $1/2$. Also $\cos(9/4)<0$ and

$$\cos(7/4)-\cos(9/4)=2\sin(2)\sin(1/4)>1/8.$$

The sine bounds follow from concavity on $[0,\pi/2]$ and reflection. The real difference in the order stated above therefore exceeds $B/8-2S/10^8$, and the imaginary difference exceeds $B-2S/10^8$. Each is greater than $S/200000>1/(4\cdot10^9)$.

**Verification scope.** [CotangentPhase.lean](../lean/CotangentPhase.lean) proves the input lock. [FirstPair.lean](../lean/FirstPair.lean) proves the wave and integral projection identities, the scalar estimate for a paired zero, and the component gaps given the central and error bounds. The analytic derivations of those bounds in sections 2–4 remain written proofs.

**Numerical cross-check only.** Evaluating the integrand directly with the logarithmic derivative of the gamma-zeta product on both $\Re s=-1/6$ and $\Re s=1/2$, using $t=k/32$ for $-128\le k\le128$ with equal weights $1/(64\pi)$, gave the following values on both segments to the precision shown. The proof does not use this quadrature.

| Node | Real part | Imaginary part |
|---|---:|---:|
| $9/2$ | −0.257279987 | +0.318674097 |
| $-7/2$ | −0.020144112 | −0.111203154 |
