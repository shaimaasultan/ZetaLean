# How far the Gaussian cotangent cell transfers the exclusion

For $T=|t|\ge5$ and $0<\beta<1$ the following implication holds unconditionally:

$$\boxed{\zeta(\beta+it)=0\quad\Longrightarrow\quad
\frac1{19\log T}<\beta<1-\frac1{19\log T}.}$$

For $T\le5$ the [theta integral estimate](FirstPair.md#2-bounds-for-the-actual-completed-logarithmic-derivative) already excludes all strip zeros. This is a classical logarithmic zero-free region argument expressed through the paper's mirror cell. It improves the width obtained in [HalfTransfer](HalfTransfer.md) for large heights. It makes no claim of improving known general zero-free regions.

## 1. Keep the original argument

In [ShiftTest](../lean/ShiftTest.lean) the corrected transform $F$ has precisely the zeta zeros for $0<\Re s<2$ and is nonzero on $1+it$. For $1/2<\Re s<1$, the shifted transform $D(1/2-s)$ is nonzero. Dividing $F(s)$ by this transform preserves every zero of $F(s)$. The shifted transform samples $\eta(s+1/2)$ while the reflected transform $D(1-s)$ samples $\eta(s)$. The functional equation relates $s$ to $1-s$. A division by the shifted value gives no implication that $\eta(s)$ is nonzero.

Instead measure the original zeros through the logarithmic derivative. This keeps their multiplicities, with no division at a candidate zero.

## 2. The fifth power of the mirror cell

For $a=\cos\theta,b=\sin\theta$, the paper's [Gaussian cell](GaussianGamma.md) is

$$\Delta(a,b)=8a^2b^2=2\sin^2(2\theta)
=\frac2{1-\cot(2\theta)\cot(\pi-2\theta)}.$$

Use the continuous sine expression at the axes. For each prime power $n$ assign the real phase $u=t\log n$ and take $\theta=(\pi-u)/4$. This evaluates the same angular function on the unit circle. It does not identify this angle with the argument of a Gaussian prime of norm $n$.

$$16\Delta^5=16(1+\cos u)^5
=126+210\cos u+120\cos(2u)+45\cos(3u)+10\cos(4u)+\cos(5u).$$

Put $L=\log T$, $h=1/(5L)$, $\sigma=1+h$, and $A_k=-\Re(\zeta'/\zeta)(\sigma+ikt)$. Multiplying the cell identity by $\Lambda(n)n^{-\sigma}$ and summing gives

$$0\le126A_0+210A_1+120A_2+45A_3+10A_4+A_5.$$

This uses the absolutely convergent logarithmic derivative of the Euler product at $\sigma>1$. The fifth power acts on the prime-power phases, a different operation from taking a higher moment in the alternating integral.

## 3. Retain the two actual reflected zeros

At the real point $A_0\le1/h+h$. Indeed $\zeta(\sigma)\ge1/h$, and $\sum_{n\ge1}(\log n)n^{-\sigma}\le 1/h^2+1$ by integrating the unimodal summand and adding its maximum. The maximum is $1/(e\sigma)<1$.

For $1\le k\le5$ put $w=\sigma+ikt$ and $y=kT$. The paired product in [FirstPair §2](FirstPair.md#2-bounds-for-the-actual-completed-logarithmic-derivative) gives

$$A_k=H(w)-\sum_{\rho}\frac{\sigma-\Re\rho}{|w-\rho|^2},\quad
H(w)=\Re\left(\frac1w+\frac1{w-1}+\frac12\frac{\Gamma'}{\Gamma}(w/2)\right)-\tfrac12\log\pi.$$

All zero contributions in the sum are positive, counted with multiplicity. The paired expansion converges and the real terms are summable by the reciprocal-square bound there.

For clarity, $H(w)\le L/2$ throughout this range. In the Euler limit for the logarithmic derivative of gamma take $x=\sigma/2\in(0,1)$ and $Y=y/2$. The sum of $f(n+x)$, $0\le n\le N$, with $f(u)=u/(u^2+Y^2)$ differs from $\int_0^{N+1} f$ by at most its total variation $1/Y$. Subtracting from $\log N$ and passing to the limit gives $\Re(\Gamma'/\Gamma)(w/2)\le\log Y+1/Y$. Thus

$$H(w)-L/2\le\tfrac12\log(k/(2\pi))+1/y+1.4/y^2<0.$$

For $k\le3$ use $k/(2\pi)<1/2$, $y\ge5$ and $\log2\ge2/3$. For $4\le k\le5$ use $k/(2\pi)<5/6$, $y\ge20$ and $\log(5/6)\le-1/6$.

Suppose $\beta\ge1-1/(19L)$ is a zero's real part at height $t$. Its distinct horizontal reflection $1-\beta+it$ is also a zero. With $d=\sigma-\beta$, retaining both terms gives

$$A_1\le L/2-1/d-1/(h+\beta)\le L/2-1/d-1/2.$$

Here $0<d\le24/(95L)$ and $h+\beta<2$. Consequently

$$0\le (630+193)L+126h-210(95L/24)-105
=-\tfrac{33}4L+126h-105<0.$$

This contradiction excludes the right edge. Reflection excludes the left. By the earlier zero equivalences the same exclusion applies to the original alternating Gaussian integral and corrected cotangent transform in the open strip.

## 4. Where the transfer stops

The positive inequality gives an upper bound of order $\log T$ for the retained zero contributions. At a fixed displacement from the edge, the two contributions stay bounded as $T$ grows. Even optimizing $h$ in the last estimate cannot force a contradiction for such a displacement at arbitrary height. The proof discarded the other zeros' contributions. For example, writing $Z_k=\Re(\xi'/\xi)(\sigma+ikt)$ and $c_k$ for the five positive-frequency coefficients, a candidate pair requires

$$210\left(\frac1d+\frac1{h+\beta}\right)
\le 126 A_0+\sum_{k=1}^5 c_k H(\sigma+ikt)
-\left(\sum_{k=1}^5 c_k Z_k-210\left(\frac1d+\frac1{h+\beta}\right)\right).$$

The bracket is the contribution of all remaining terms. A sufficiently strong lower bound for it would tighten the test. No bound closing the half-unit gap is proved here.

[MirrorStrip.lean](../lean/MirrorStrip.lean) checks the shifted ratio equivalence, angular substitution, six coefficients and scalar contradiction given the stated inequalities. The Euler summation, gamma estimate and completed-product argument are written proofs.
