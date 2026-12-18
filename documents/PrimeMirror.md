# Proposition 25 and collective cancellation for the cotangent lattice

Use the exact kernel $K(x)=\pi(1-1/\cosh(\pi x))/\sinh(\pi x)$ of [AlternatingLock](AlternatingLock.md) and write $D$ for its Mellin transform. Retain the [Gaussian angles](GaussianFold.md) $\alpha_n=\arctan(1/n)$, $A_n=\cos(4\alpha_n)$, $r_n=\sqrt{n^2+1}$, $L_n=\log r_n$. The index $q$ below runs over odd rational primes.

## 1. The mirror and its scope

For an inert prime in a quadratic order the quotient is a field of $p^2$ elements. Frobenius fixes the ground field, and its fixed elements are exactly that field since $X^p-X$ has at most $p$ roots. Hence it sends the other generator to its conjugate. In the Gaussian case one can calculate directly for odd $p$,

$$(x+iy)^p\equiv x+i(-1)^{(p-1)/2}y\pmod p.$$

Thus the inert primes $3\bmod4$ reflect and the split primes $1\bmod4$ fix. The Lean proof works in any commutative ring of characteristic $p$ containing a square root of $-1$.

There are two different primes in the proposed application. An odd divisor $p$ of $q^2+1$ must split since $q$ has order four modulo $p$. The prime $q$ itself can be inert, but $q+i\equiv i\bmod q$. Thus its Frobenius congruence sees only the unit. It gives no equality of ordinary complex phases. Even actual complex conjugation preserves $A_q$.

To test multiplication of the angle before reduction put $B_q=\cos(4q\alpha_q)$. Integrating $u^2/(1+u^2)$ from 0 to $1/q$ gives $0\le1-q\alpha_q\le1/(3q^2)$. Hence

$$|B_q-\cos(4)A_q|\le 4/(3q^2)+8/q^2<10/q^2.$$

Consequently $\sum_q(B_q-\cos(4)A_q)L_q r_q^{-w}$ converges absolutely and locally uniformly for $\Re w>-1$. In particular the powered sum has exactly the same possible poles as the original one in the target region, scaled by the nonzero number $\cos(4)$. Subtracting the scaled sum cancels the common part without controlling its poles.

## 2. What the two prime classes contribute collectively

Put $a_n=A_n L_n$ for odd primes and zero otherwise. For $\Re w>1$ pair $4k-1$ and $4k+1$ at the same lattice node $4k$. Then

$$G(w)=\sum_{k\ge1}\frac{4-a_{4k-1}-a_{4k+1}}{(4k)^w}+E(w),$$

where $E$ is holomorphic for $\Re w>0$. Indeed $1/(w-1)-4^{1-w}\zeta(w)$ has a removable singularity at 1, and replacing $r_{4k\pm1}^{-w}$ by $(4k)^{-w}$ costs $O((1+|w|)k^{-\Re w-1})$ locally by the derivative of $x^{-w}$. Multiplication by $a_n=O(\log n)$ preserves summability there. In particular the difference of the two weights multiplies a difference of frequencies and is harmless in this decomposition. The principal coefficient is their **sum**. It does not disappear under the mirror.

## 3. An unconditional collective estimate

For $a=1$ or $1/2$, define $J_a(y)=y^{-a}K(1/y)$. Its Mellin transform is $D(a-w)$ on $\Re w<1+a$. The first-prime error for the actual coefficients is

$$S_a(X)=\int_1^\infty J_a(x/X)\,dx-\sum_{q>2}A_qL_q J_a(r_q/X).$$

Here and below sums labeled $q$ run over primes. For $1<\Re w<1+a$ the Mellin transform $\int_0^\infty S_a(X)X^{-w-1}dX$ is exactly $D(a-w)G(w)$ by absolute convergence and substitution.

**Written result.** For $X\ge2$,

$$S_1(X)=O(\sqrt X).$$

Proof. First replace $A_qL_q,r_q$ by $\log q,q$. The error is $O(1)$ uniformly for either kernel. Indeed $J_a$ and $yJ_a'(y)$ are bounded, $|A_q L_q-\log q|\ll (\log q)/q^2$ and $|\log(r_q/q)|\le1/(2q^2)$. The logarithmic change of variable permits a mean value estimate.

Next include 2 and all prime powers with weight $\log p$ for $p^j$. These additions cost $O(\sqrt X)$ for either kernel. Indeed the product of primes in $(m,2m]$ divides $\binom{2m}{m}\le4^m$. Summing over powers of two gives $\vartheta(Y)=\sum_{p\le Y}\log p\ll Y$. The total weight of higher powers through $Y$ is therefore
$$\sum_{2\le j\le\log_2 Y}\vartheta(Y^{1/j})\ll\sqrt Y+Y^{1/3}\log Y\ll\sqrt Y.$$
Use boundedness below $X$ and sum over dyadic intervals beyond $X$ with $J_a(y)\ll y^{-1-a}$ for $y\ge1$.

The resulting error has transform $D(a-w)[1/(w-1)+\zeta'(w)/\zeta(w)]$ by the absolutely convergent logarithmic derivative of the Euler product. For $a=1$ this is

$$ (2^w-1)H(w)(1-2^{1-w})
\left[\frac{\zeta(w)}{w-1}+\zeta'(w)\right],\qquad H(w)=\frac{\pi}{\sin(\pi w/2)}.$$

The singularity at 1 is removable since the double poles cancel and $1-2^{1-w}$ has a simple zero. No zeta zero causes a pole. Mellin inversion on $\Re w=5/4$ can therefore be moved to any fixed $\Re w=\delta$ with $0<\delta<1/2$. For completeness, polynomial growth on these lines and between them follows from

$$\zeta(w)=\frac{w}{w-1}-w\int_1^\infty\{x\}x^{-w-1}\,dx$$

and its derivative, first by partial summation and then continuation to $\Re w>0$. The factor $H$ decays as $O(e^{-\pi|\Im w|/2})$, so the horizontal integrals vanish and the new line costs $O_\delta(X^\delta)$. In particular taking $\delta=1/4$ and separating the squares from higher powers gives
$$S_1(X)=\sum_p\log p\,J_1(p^2/X)+O(X^{1/3}\log X).$$
The square term is $O(\sqrt X)$ by the preceding dyadic bound. The Gaussian angular displacement is included in the error.

## 4. Why the extra half-shift remains decisive

For $a=1/2$ the angular and prime-power errors above still obey the same bounds. But $D(1/2-w)$ is **nonzero** throughout $1/2<\Re w<1$ by [ShiftTest](ShiftTest.md). At a possible zero $\rho$ of order $m$ in this strip the transform of $S_{1/2}$ has residue $mD(1/2-\rho)\ne0$. The contour shift of section 3 would have to account for those poles. The estimate for $S_1$ does not bound $S_{1/2}$, because the kernel ratio has a pole wherever $D(1-w)$ vanishes and the numerator does not.

It would suffice to prove $S_{1/2}(X)=O_\epsilon(X^{1/2+\epsilon})$ for every $\epsilon>0$. The integral at $X\to0$ converges for $\Re w<3/2$ by the large-argument decay of $J_{1/2}$. The proposed bound at infinity would then continue the transform holomorphically through the target strip and exclude every such residue. This would prove the half-unit disk condition for the corrected $F$. This last estimate has **not** been proved.

[PrimeMirror.lean](../lean/PrimeMirror.lean) verifies both Frobenius actions, invariance of the fourth cosine, the finite pairing algebra and the scalar angular bound given its input inequalities. The analytic estimates in this note are separate written arguments.
