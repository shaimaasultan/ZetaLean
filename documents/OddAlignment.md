# Odd nodes and simultaneous cancellation at arbitrary height

## The new odd-integer identity

Let $u=\pi s/4$. In the screenshot, $a=H(s)/\pi$ and $b=-1/\sin(2u)$ cancel everywhere they are defined by gamma reflection. The new second angle is $u-\pi/2$. Thus

$$d(s)=a+b+c=\tfrac12-\cot(2u)\tan u=\tfrac12\tan^2 u.$$

This is a meromorphic identity. At $s=2n+1$ the first cotangent vanishes, $a=(-1)^n$, $b=-(-1)^n$, and $d=1/2$. In the reverse direction $d=1/2$ implies $\cos(2u)=0$, hence $s$ is an odd integer even if complex arguments are allowed. There is no such point at nonzero height. Under the extra half-shift $s=1/2+z$, the earlier [ratio](FoldShift.md) is $U=\tan(\pi z/2)$. The odd-node condition on $s$ is $U=\pm1$ where defined. The desired condition at a strip zero is $\Re U=0$.

## Exact dependence of the two components

Use the actual [alternating cotangent transform](AlternatingLock.md) with $H(s)=\pi/\sin(\pi s/2)$,

$$D(s)=(2^{1-s}-1)(1-2^s)H(1-s)\zeta(1-s).$$

For $s=1/2+v+it$, $0<v<1/2$, write $A=D(s)$ and $B=D(1/2-v+it)=\overline{D(1-s)}$. Use $E=(A+B)/2$ and $Q=(A-B)/(2v)$. Direct substitution of the functional equation gives

$$A=M(s)\overline B,\qquad
M(s)=2(2\pi)^{-s}\Gamma(s)\sin(\pi s/2).$$

Indeed the elementary powers of two are symmetric, and the cosine from the functional equation cancels the denominator of $H(1-s)$. No zeta value is canceled. Therefore

$$4v\Re(E\overline Q)=(|M|^2-1)|B|^2,\qquad
2(|E|^2+v^2|Q|^2)=(|M|^2+1)|B|^2.$$

In particular the second channel does not supply an independent nonzero value when the first loses its common zeta factor.

## A uniform estimate at all heights $T=|t|\ge15/2$

Set $\kappa(T)=\log(T/(2\pi))-1/T$. We have $\kappa(T)>0$ since $\log x\ge 1-1/x$ and $2\pi+1<15/2$. Then

$$|M(1/2+v+it)|\ge e^{v\kappa(T)}>1.$$

Here are details using only the Euler limit for gamma (also in Mathlib as Complex.GammaSeq_tendsto_Gamma). In that limit $\Gamma_N(s)=N^s N!/\prod_{n=0}^N(s+n)$, the horizontal derivative of $\log|\Gamma_N|$ equals

$$\log N-\sum_{n=0}^N f(n+\sigma),\qquad f(x)=x/(x^2+T^2).$$

Each sample for $0\le\sigma\le1$ differs from the integral on its unit interval by at most the variation there. The total variation is $1/T$ since $f$ rises from zero to $1/(2T)$ and decreases to zero. The sum is thus at most $\frac12\log(((N+1)^2+T^2)/T^2)+1/T$. Integrate the lower bound on the derivative from $1/2$ to $1/2+v$ and then take the limit. The gamma log modulus increases by at least $v(\log T-1/T)$. Also $|\sin(\pi s/2)|^2=(\cosh(\pi t)-\cos(\pi\sigma))/2$ increases. Finally $|M(1/2+it)|=1$ by gamma reflection. This proves the estimate.

Combining both identities gives the unconditional inequality

$$2v\Re(E\overline Q)\ \ge\
\tanh(v\kappa(T))\bigl(|E|^2+v^2|Q|^2\bigr).$$

It holds even at a possible common zero. In particular for all these heights

$$ E=0\iff Q=0\iff B=0\iff \zeta(s)=0.$$

Indeed either channel vanishing forces the right side of the inequality to vanish. All elementary factors in $D(1-s)$ are nonzero here. This is a reduction to a single complex nonvanishing problem. A common zero gives equality $0=0$.

## Lower heights

For $|t|\le5$ the [theta estimate](FirstPair.md#2-bounds-for-the-actual-completed-logarithmic-derivative) excludes all strip zeros. The same section gives $L(1)=\xi'(1)/\xi(1)<1/29$ and a paired product. At 1, the real contribution of the pair $\rho,1-\rho$ for each upper zero is

$$\frac{1-\beta}{(1-\beta)^2+\gamma^2}
+\frac{\beta}{\beta^2+\gamma^2}\ge\frac1{1+\gamma^2}.$$

Every term is positive. A single off-line zero gives two distinct upper zeros by reflection and conjugation. If $|\gamma|\le15/2$, they alone contribute at least $2/(1+225/4)=8/229>1/29$, impossible. Hence there is no common zero for $0<v<1/2$ at these lower heights. This does not assert the same strict dominance of the two magnitudes there.

## Test of positivity as a way to remove the common factor

The kernel $K(x)=2B_{\rm lat}(2x)-B_{\rm lat}(x)$ of the preceding note is positive. To test what positivity, reflection and the odd calibration alone imply, choose $0<d<1/2$, $a>0$, and set

$$P(s)=\frac{\cosh(ad)+\cosh(a(s-1/2))}
{\cosh(ad)+\cosh(a/2)}.$$

This multiplier preserves reflection, reality and the normalization at 0 and 1. The comparison transform $P D$ is still the Mellin transform of a strictly positive kernel. Its numerator kernel is

$$\cosh(ad)K(x)+\tfrac12 e^{-a/2}K(e^{-a}x)+\tfrac12 e^{a/2}K(e^a x),$$

as follows by substitution. The same $M$, odd gamma calibration and alignment inequality hold. Yet $P$ introduces simultaneous zeros at $1/2\pm d+(2k+1)\pi i/a$. This comparison changes the exact alternating coefficients. It demonstrates why the proof still needs a nonvanishing estimate specific to those coefficients. It supplies no counterexample for zeta.

[OddAlignment.lean](../lean/OddAlignment.lean) verifies the odd-node value, the undivided transform reflection, the gap identity and the equivalence of channel zeros under strict multiplier dominance. The analytic estimates and kernel comparison above are written proofs.
