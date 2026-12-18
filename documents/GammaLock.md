# The half-argument gamma factors and the alternating cotangent lattice

## Integer check

Set $H(s)=\Gamma(s/2)\Gamma(1-s/2)=\pi/\sin(\pi s/2)$. This is the half-argument quantity displayed in the screenshot. The target in [FoldShift](FoldShift.md) is $G(s)=\Gamma(s)\Gamma(1-s)$. They obey

$$H(s)H(1-s)=2\pi G(s),\qquad H(s+2)=-H(s).$$

Thus $H(4k+1)=\pi$ and $H(4k+3)=-\pi$, with simple poles at even integers. At $s=5$ the third expression as typed in the image is $0\cdot1-\pi=-\pi$. Writing $u=\pi s/4$ gives its continuation

$$\cot(2u)\cot(\pi/2-u)-\pi=(1-\tan^2 u)/2-\pi.$$

It equals $-\pi$ at every odd integer. It has a pole at $4k+2$ and a removable singularity at $4k$ with limit $1/2-\pi$. The raw product is undefined at every even integer. The displayed positive value at 5 cannot follow from the typed expression.

## Keeping the actual zeta coefficients

Use the alternating function $\eta(s)=(1-2^{1-s})\zeta(s)$ already used for the paper's balance. For $x>0$ put

$$k_n(x)=\frac{2x}{x^2+n^2},\quad
B(x)=\sum_{n=1}^\infty(-1)^{n-1} k_n(x),\qquad
E(x)=k_1(x)-B(x)=k_2(x)-k_3(x)+\cdots.$$

These are the even and odd lattice contributions of the cotangent. Indeed the paired partial fractions $\pi\coth(\pi x)=1/x+\sum_{n\ge1}k_n(x)$ follow by logarithmic differentiation of the sine product at $ix$. Subtract twice the even terms to get

$$B(x)=1/x-\pi/\sinh(\pi x)
=1/x-i\pi[\cot(i\pi x/2)-\cot(i\pi x)].$$

This is the difference of the two cotangents selected by parity. Both $B$ and $E$ are strictly positive by the alternating series test. Let $T(s)=\int_0^\infty E(x)x^{s-1}\,dx$ in $0<\Re s<1$. The substitution $x=n\sqrt u$ and the beta integral give

$$\int_0^\infty k_n(x)x^{s-1}\,dx
=n^{s-1}\frac{\pi}{\cos(\pi s/2)}
=n^{s-1}H(1-s).$$

The alternating partial sums for $E$ are bounded by $k_2$, integrable with the weight $x^{\Re s-1}$. Dominated convergence therefore gives

$$T(s)=H(1-s)(1-\eta(1-s)).$$

At an actual strip zero $\rho$, the functional equation kills $\eta(\rho)$ and $\eta(1-\rho)$ simultaneously. No division by a zeta value is used. Consequently

$$T(\rho)=H(1-\rho),\qquad T(1-\rho)=H(\rho),\qquad
T(\rho)T(1-\rho)=2\pi G(\rho).$$

## Testing the balance with the extra half-shift

Write $s=1/2+v+it$, $F=\sin(\pi v)$ and $C=\cosh(\pi t)$. The two squared denominators $|\cos(\pi s/2)|^2,|\sin(\pi s/2)|^2$ are $(C-F)/2,(C+F)/2$. At each actual zero this gives the unconditional relative error

$$\frac{|T(\rho)|^2-|T(1-\rho)|^2}{|T(\rho)|^2+|T(1-\rho)|^2}
=\frac{F}{C},\qquad |F/C|\le 2e^{-\pi|t|}.$$

Already at $|t|=14$ the upper bound is below $2\cdot10^{-19}$ for every possible horizontal location. The [extra half-shift ratio](FoldShift.md) $U=\tan(\pi(s-1/2)/2)$ gives the same quantity as $2\Re U/(1+|U|^2)$, since $T(\rho)/T(1-\rho)=\tan(\pi\rho/2)=(1+U)/(1-U)$. The completed half-shift comparison in FoldShift controls a different pair of values.

For a direct test of cancellation put $e(u)=e^{u/2}E(e^u)$. The two terms being compared are Fourier integrals of $e(u)e^{\pm vu}$ at the same frequency, using conjugation for the second. A midpoint-even $e$ would force equal magnitudes. Here the explicit formula gives

$$e(u)\sim e^{-u/2}\quad(u\to+\infty),\qquad
e(u)\sim(2-\pi^2/6)e^{3u/2}\quad(u\to-\infty).$$

Thus the required pointwise symmetry fails for this actual tail. Even adding a constant multiple of the canceled kernel $e^{u/2}B(e^u)$ cannot fix it. Its leading right tail is also $e^{-u/2}$ and its left tail is $O(e^{3u/2})$, so the only candidate is subtraction of one copy. Then $E-B=k_1-2B$ is asymptotic to $-2/x^3$ at infinity and $(2-\pi^2/3)x$ at zero. The weighted exponents still disagree.

An exact equality of the two Fourier magnitudes specifically at each zero remains open. For $t\ne0$ it is equivalent to $\Im G(\rho)=0$ and to both residue tests. The exponential estimate cannot replace equality since the [folded increment](FoldSlope.md) uses $F^2$, recovering the lost factor $C^2$.

[GammaLock.lean](../lean/GammaLock.lean) checks the gamma identities for the balance test, the implication from the zeta zero to the two closed-form tail values, and the equivalences. The lattice expansion, Mellin integral and tail asymptotics above are written proofs.
