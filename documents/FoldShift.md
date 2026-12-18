# Figure 1, the extra half-shift and the folded increment

I interpret the extra shift as the two arguments $s-1/2$ and $s+1/2$. The unshifted calculation is separate. [FoldShift.lean](../lean/FoldShift.lean) checks the cross-multiplied zeta identity, cotangent modulus, reflection of the integrand and finite pair inequalities. The product and integral deductions below are written arguments.

## 1. What cancels on pages 11–12

Write $\theta=\pi s/2$ and $R(s)=\zeta(1-s)/\zeta(s)$. By the [functional equation](../lean/ZetaLean.lean#L1762), the meromorphic continuation of this quotient is $2(2\pi)^{-s}\Gamma(s)\cos\theta$. At a strip zero the raw quotient is $0/0$. The continuation is regular and nonzero there.

Page 11 uses $e^{i\pi s}-\cos(\pi s)=i\sin(\pi s)$ and gamma reflection. Equation (4) then has multiplier

$$2^s\pi^s\cdot\tfrac12\cdot2^{1-s}\pi^{-s}\tan\theta\cot\theta=1.$$

On page 12 the complementary cotangent is $\cot(\pi(1-s)/2)=\tan\theta$. Thus the half times the product is $1/2$ throughout the open strip. In particular this algebra does not depend on whether $\Re s=1/2$. Differentiating the ratio also loses the zero. Near a zero of order $m$, the two terms in

$$\frac{R'}{R}=-\frac{\zeta'}{\zeta}(1-s)-\frac{\zeta'}{\zeta}(s)$$

have opposite principal parts. The actual completed slope $L=\xi'/\xi$ retains $m/(s-\rho)$. Since $F(1-s)=-F(s)$ and $L(1-s)=-L(s)$, the signed quantity $-F\Re L$ is unchanged by reflection.

## 2. The normalization window and the sine factor

Let $G(s)=\Gamma(s)\Gamma(1-s)$ and $K(s)=\cot(\pi s)\cot(\pi(1-s))$. The proof sketch's last equality $|G|=|K-\pi|$ fails. At $s=1/4$ the two sides are $\pi\sqrt2$ and $1+\pi$. More importantly, on $s=1/2+it$ with $t\ne0$ put $u=1/\cosh(\pi t)\in(0,1)$. Then $K=\tanh^2(\pi t)=1-u^2$ and $|G|=\pi u$. The proposed right side exceeds the left by $(1-u)(\pi-1-u)>0$.

The exact identities for the two different angular scales are

$$G(s)=\frac{\pi}{\sin(\pi s)}
=\frac{\pi}{2}\left(\cot\frac{\pi s}{2}+\cot\frac{\pi(1-s)}2\right),\qquad
G(s)^2=\pi^2(1-K(s)).$$

The first uses $\cot\theta+\tan\theta=2/\sin(2\theta)$. The second uses $K=-\cot^2(\pi s)$. In particular $|G|^2=\pi^2|1-K|$. The zeros of $\sin(\pi s)$ at integers give poles of $G$. The reciprocal $1/G$ vanishes there. Neither has a zero inside the open strip.

The phase supplies a location test. Since $\Im\sin(\pi s)=-F(s)\sinh(\pi t)$,

$$\Im G(s)=\frac{\pi\sinh(\pi t)}{|\sin(\pi s)|^2} F(s).$$

For $t\ne0$ in the strip the gamma product is real exactly at the midpoint. Equivalently the two half-angle cotangents there are conjugates. Proving reality of $G(\rho)$ at each nontrivial zero would kill the increment. Reflection only gives $G(1-\rho)=G(\rho)$, while conjugation gives $G(\bar\rho)=\overline{G(\rho)}$. Equating these two values is the missing condition.

## 3. A gamma-free ratio from the extra shift

Put $z=s-1/2$. Gamma recurrence and the quarter-turn of the cosine give

$$T(s)=-\frac{2\pi}{z}\frac{R(z+1)}{R(z)}
=-\frac{2\pi}{z}\frac{\zeta(-z)\zeta(z)}{\zeta(1-z)\zeta(1+z)}
=\tan\frac{\pi z}{2}.$$

Indeed $\Gamma(z+1)/\Gamma(z)=z$ and $\cos(\pi(z+1)/2)=-\sin(\pi z/2)$. Lean proves the identity after clearing denominators wherever the two functional equations apply. Quotients here and below use continuation at removable singularities. There is no division by $\zeta(s)$ at the original zero.

The two cotangents are $(1-T)/(1+T)$ and $(1+T)/(1-T)$, so their product still loses the location. Keeping the individual modulus or the real part of $T$ preserves it. For $s=1/2+v+it$,

$$F(s)=|\sin\theta|^2(1-|\cot\theta|^2)
=(\cos(\pi v)+\cosh(\pi t))\Re T(s).$$

The last equality follows by multiplying the centered tangent by the conjugate of its denominator. The prefactor is positive in the strip. At the midpoint $T=i\tanh(\pi t/2)$. The [increment formula](FoldSlope.md) now reads

$$\lim_{M\to\infty}(J(2M)-J(M))=
\frac{\pi\log2}{2}\sum_\rho |m_\rho W(\rho)|^2
(\cos(\pi(\beta-1/2))+\cosh(\pi\gamma))^2(\Re T(\rho))^2.$$

Here $\rho=\beta+i\gamma$. The missing step is $\Re T(\rho)=0$ for each zero. The shifted ratio itself is independent of the original zero condition.

## 4. What the completed function does force at half-shift

For $v>0$, $h>0$ compare $|\xi(s+h)|$ to $|\xi(s-h)|$. For a reflected pair at ordinate $\gamma$, set $y=t-\gamma$ and $d=|\beta-1/2|$. Its product of squared distances is $P(v)=((v-d)^2+y^2)((v+d)^2+y^2)$. Then

$$P(v+h)-P(v-h)=8vh(v^2+h^2+y^2-d^2).$$

At $h=1/2$ this is strictly positive by the strip bound. For a single centered zero the squared-distance difference is $4vh>0$. In the [even product](FirstPair.md#2-bounds-for-the-actual-completed-logarithmic-derivative) group conjugate quartets, so the normalization constants cancel and the partial ratios are increasing and strictly greater than one after the first group. If the denominator vanishes the numerator is still nonzero since its real argument exceeds one. Hence unconditionally

$$|\xi(s+1/2)|>|\xi(s-1/2)|\qquad(\Re s>1/2).$$

Away from zeros the centered logarithmic difference divided by $2h$ tends to $\Re L(s)$. The obstacle to shrinking the shift is exact. A split pair reverses the comparison inside $v^2+y^2<d^2-h^2$. At any proposed right-hand zero $\rho$, take $s=\rho-h$ with $0<h<d$ sufficiently small. Then $\xi(s+h)=0$ and $\xi(s-h)\ne0$ by isolation. Thus positivity at the single half-shift cannot be passed to arbitrarily small shifts by continuity.

## 5. Test with the same gamma factor and all the same shifted ratios

Let $a=1/4+6i$, $Q(z)=(z^2-a^2)(z^2-\bar a^2)$ and $B(s)=Q(s-1/2)/Q(1/2)$. Then $B(1-s)=B(s)$, $B$ respects conjugation and $B(0)=B(1)=1$. The comparison function $Z=B\zeta$ preserves the pole residue at one and the exact gamma functional equation. Its meromorphic reflection ratio is **identical** to $R$ at every argument, so every half-shifted ratio above is identical too.

Yet its completion $B\xi$ gains four off-line zeros, each with $F^2=1/2$. Its increment limit is strictly positive by the local pole calculation, even if a new zero coincides with an existing one. This example also preserves the completed half-shift inequality by section 4. It tests the sufficiency of the identities and makes no claim that $Z$ is the Riemann zeta function. An argument using only the shared reflection ratios cannot distinguish these zero sets.
