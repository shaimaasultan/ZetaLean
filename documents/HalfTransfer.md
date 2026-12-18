# Transferring the reflected prime estimate to the half-shift

For the exact Gaussian-angle prime error $S_a$ of [PrimeMirror](PrimeMirror.md) the following is an unconditional written estimate for some $c>0$ and sufficiently large $X$,

$$|S_{1/2}(X)|\ll X\exp\left(-\frac{c\log X}{(\log\log X)^9}\right).$$

It gives $o(X/(\log X)^N)$ for each fixed $N$, but no fixed power saving. The exponent 9 comes from the elementary trigonometric zero-free region derived below. This is an application of that classical method to the paper's transform, with no claim of a new general zero-free region.

## 1. Exact transfer and the missing inverse

Keep $K(x)=\pi(1-1/\cosh(\pi x))/\sinh(\pi x)$, $J_a(y)=y^{-a}K(1/y)$, and $D$ the Mellin transform of $K$. Write

$$V_a(X)=\int_1^\infty J_a(x/X)\,dx-\sum_{n\ge2}\Lambda(n)J_a(n/X).$$

Here $\Lambda(p^j)=\log p$ and other entries vanish. The angular and radial change in [GaussianFold](GaussianFold.md) costs $O(1)$ and the prime powers cost $O(\sqrt X)$ for either shift by [PrimeMirror §3](PrimeMirror.md). Thus $S_a=V_a+O(\sqrt X)$ for $X\ge2$. These bounds keep the original first-prime target unchanged.

Use $\widehat V(w)=\int_0^\infty V(X)X^{-w-1}dX$ and set

$$P(w)=\frac1{w-1}+\frac{\zeta'}{\zeta}(w),\quad
B(w)=(2^w-1)\frac{\pi}{\sin(\pi w/2)},\quad
M(w)=\frac{D(1/2-w)}{B(w)}.$$

Absolute convergence on $1<\Re w<3/2$ gives $\widehat V_a=D(a-w)P(w)$. The reflected factor is $D(1-w)=B(w)\eta(w)$, where $\eta(w)=(1-2^{1-w})\zeta(w)$. Consequently

$$\boxed{\eta(w)\widehat V_{1/2}(w)=M(w)\widehat V_1(w).}$$

The known reflected estimate transfers directly to the **alternating average** $\Phi(X)=\sum_{n\ge1}(-1)^{n-1}V_{1/2}(X/n)$. Indeed its transform is

$$D(1/2-w)(1-2^{1-w})\left[\frac{\zeta(w)}{w-1}+\zeta'(w)\right].$$

The pole at one is removable and there are no poles at zeros. Moving to any fixed $0<\Re w=\delta<1$ gives $\Phi(X)=O_\delta(X^\delta)$ by the polynomial zeta bounds from [PrimeMirror](PrimeMirror.md) and the exponential sine denominator. This strong bound by itself does not detect any zero.

Now remove just the alternating lattice's dyadic factor. Let

$$W(X)=V_{1/2}(X)-2V_{1/2}(X/2).$$

Then

$$\boxed{\widehat W(w)=\frac{M(w)}{\zeta(w)}\widehat V_1(w),\qquad
W(X)=\sum_{n\ge1}\mu(n)\Phi(X/n).}$$

For the second formula, $\Phi(X)=\sum_n W(X/n)$ by separating even indices. Apply Möbius inversion. All double sums converge absolutely for each fixed $X$ since $V_{1/2}(Y)=O(Y^{3/2})$ at zero. The same dilation sum on the prime-power part uses $\sum_{d\mid n}\Lambda(d)=\log n$.

At a putative zero $\rho$ with $1/2<\Re\rho<1$ of order $m$, the residue of $\widehat W$ is

$$m(1-2^{1-\rho})D(1/2-\rho)\ne0$$

by [ShiftTest](ShiftTest.md). Thus the Möbius inverse restores every right-hand zero, even with multiplicity. Taking absolute values in the inverse sum only gives $O(X)$ by splitting at $n=X$ and using the two bounds on $\Phi$. This pinpoints the lost cancellation.

## 2. How far the inverse can be controlled

Here are details for an unconditional bound that does preserve the residues. Let $t$ be large in absolute value, $L=\log(3+|t|)$. Uniformly for $1-1/L\le\sigma\le5/4$,

$$|\zeta(\sigma+it)|\ll L,\qquad |\zeta'(\sigma+it)|\ll L^2.$$

Indeed, with $N=\lceil|t|\rceil$, partial summation gives

$$\zeta(w)=\sum_{n\le N}n^{-w}+\frac{N^{1-w}}{w-1}
-w\int_N^\infty \{x\}x^{-w-1}dx.$$

The sum is $O(L)$ since $n^{1/L}\le e$ up to $N$. The remaining terms are $O(1)$. Differentiation at fixed $N$ costs at most another factor $O(L)$.

On $\sigma>1$, apply $3+4\cos u+\cos(2u)=2(1+\cos u)^2\ge0$ to the Euler logarithm at each prime power with $u=jt\log p$. Exponentiating gives

$$\zeta(\sigma)^3|\zeta(\sigma+it)|^4|\zeta(\sigma+2it)|\ge1.$$

Take $d=c_0/L^9$, $\sigma=1+d$. Since $\zeta(1+d)\le1+1/d$, this gives $|\zeta(1+d+it)|\ge c_1d^{3/4}L^{-1/4}$. Moving horizontally to any point in $[1-d,1+d]$ costs at most $2C dL^2$ by the derivative bound. The ratio of this cost to the lower bound is at most $(2C/c_1)c_0^{1/4}$. Fix $c_0>0$ sufficiently small so that this is at most $1/2$. We obtain

$$|\zeta(\sigma+it)|^{-1}\ll L^7 \quad(1-d\le\sigma\le1+d).$$

Farther right the absolutely convergent reciprocal Euler product gives $|1/\zeta|\le\zeta(\sigma)\ll L^9$. On any remaining bounded range of heights, nonvanishing on $\Re w=1$ and compactness allow a smaller $c_0$ with the same regional bound. The pole at one is a removable zero of the reciprocal. Choose $c_0$ also small enough that $1-d\ge3/4$ everywhere.

This gives the corrected $F$ a zero-free disk about each $1+it$ of radius $c_0/(\log(4+|t|))^9$ by comparing imaginary parts within distance one. This radius decreases with height.

## 3. Moving the contour without erasing poles

On $3/4\le\Re w\le5/4$, $M$ is bounded. Its sine ratio has bounded modulus, the powers of two are bounded with $|2^w-1|$ bounded below, and the zeta factor in $D(1/2-w)$ is $\zeta(w+1/2)$ in absolute convergence. The reflected transform $\widehat V_1$ decays exponentially times a polynomial on this strip by its explicit pole-free expression in [PrimeMirror](PrimeMirror.md). Hence the inverse transfer in §1 is bounded by a polynomial times $e^{-\pi|t|/2}$ throughout the region just proved. The unaveraged $\widehat V_{1/2}$ has the same bound directly from $D(1/2-w)P(w)$ and §2, since $P$ is regular at 1. This avoids dividing by any artificial dyadic zero.

For either inverse Mellin integral start at $5/4$ and truncate at $T=10\log X$. Move the finite segment to $1-c_0/(\log(3+T))^9$. The two joins and original tails are $O(X^{5/4}(1+T)^C e^{-\pi T/2})$ for some fixed $C$. The new vertical integral is bounded by a constant times $X^{1-c_0/(\log(3+T))^9}$ because the height envelope is integrable independently of $T$. This proves the opening bound after restoring the $O(\sqrt X)$ terms.

## 4. Remaining obstruction

The direct half-unit target requires $O_\epsilon(X^{1/2+\epsilon})$ for every $\epsilon>0$. It suffices to prove that bound for the Möbius sum for $W$ alone, since its nonzero residues would otherwise contradict holomorphy. The mirror of [PrimeMirror §1](PrimeMirror.md) fixes the real fourth harmonic and gives no sign rule for $\mu(n)$ in that inverse sum. Replacing $W$ by the alternating average $\Phi$ would again lose the residues.

[HalfTransfer.lean](../lean/HalfTransfer.lean) checks the multiplier algebra, nonzero residue factor, divisor inversion identities and scalar horizontal estimate. The integral identities and analytic estimates are written mathematics outside Lean.
