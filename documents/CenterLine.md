# What the line $1+it$ gives for the mirror inverse

[ShiftTest.lean](../lean/ShiftTest.lean#L100) proves $F(1+it)\ne0$ for every real $t$. The removable value at $1$ is $\pi$. The disk condition is stronger. If $F(\beta+i\gamma)=0$ with $1/2<\beta<1$, the center $1+i\gamma$ is still nonzero and the distance to that zero is $1-\beta<1/2$. The local bound in [HalfTransfer](HalfTransfer.md) does not reach this fixed radius.

## A sign obstruction for the cutoff limit

Use $W_y,J,W$ from [MirrorInverse](MirrorInverse.md) and the Mellin convention $\widehat f(w)=\int_0^\infty f(X)X^{-w-1}dX$. For every $1/2<\alpha<1$ there is **no** constant $C_\alpha$ such that

$$|W_y(X)|\le C_\alpha X^\alpha\qquad(X\ge 2,\ y\ge2).$$

This statement concerns simultaneous control of all intermediate cutoffs. It does not disprove the bound for the final sum $W$.

**Proof.** Suppose there were such a constant. Since the absolute coefficients are at most one and $\Phi(Y)=O(Y^{3/2})$ for $0<Y\le 2$, we have $W_y(X)=O(X^{3/2})$ uniformly for $X\le2$. At each fixed $X$ the absolute series converges and $W_y(X)\to W(X)$. Dominated convergence would therefore give

$$\widehat W_y(\sigma)\longrightarrow \widehat W(\sigma),\qquad \alpha<\sigma<1.$$

The same estimates give holomorphic transforms on $\alpha<\Re w<3/2$.

The finite sign corrections from section 4 of MirrorInverse give

$$\widehat W_y(\sigma)=\widehat J(\sigma)
\prod_{\substack{p\le y\\p\equiv1\ (4)}}\frac{1-p^{-\sigma}}{1+p^{-\sigma}}.$$

The product multiplies $\widehat J$. Every factor is positive. The identity follows by absolute convergence of the correcting dilation series for finite $y$ and the square-root estimate for $J$.

For $1<\Re w<3/2$, the same lattice calculation and the transfer identity give

$$\widehat J(w)=\frac{\zeta(w)L(w,\chi_4)}{(1+2^{-w})\zeta(2w)}\,\widehat W(w),\qquad
\widehat W(w)=(1-2^{1-w})D(1/2-w)
\left(\frac1{w-1}+\frac{\zeta'}{\zeta}(w)\right).$$

Under the assumed estimate these identities persist by analytic continuation near the real point 1, with removable factors combined. For real $\sigma<1$ sufficiently close to 1, $\zeta(\sigma)<0$ by its simple pole of residue one. The alternating odd series for $L(\sigma,\chi_4)$ is positive, as is $\zeta(2\sigma)$. Thus the multiplier taking $\widehat W$ to $\widehat J$ is strictly negative.

In fact $\widehat W(\sigma)<0$ there. The dyadic factor is negative, and $D(1/2-\sigma)>0$ by the integral of the positive cotangent kernel. The last parenthesis tends to Euler's constant $\gamma>0$ by the Laurent expansion at 1. Equivalently the constant term of $\zeta$ is $1-\int_1^\infty \{x\}x^{-2}\,dx>0$ by partial summation. Hence $\widehat W_y(\sigma)>0$ for every finite cutoff, whereas its proposed limit is strictly negative. This contradicts dominated convergence. The obstruction occurs arbitrarily close to the established center line.

## A sufficient moving cutoff

The failed uniform estimate is stronger than needed. For $y\ge X\ge2$, terms agree for $n\le y$, so

$$|W(X)-W_y(X)|\le 2\sum_{n>y}|\Phi(X/n)|
\ll X^{3/2}\sum_{n>y}n^{-3/2}\ll X^{3/2}y^{-1/2}.$$

In particular $W(X)=W_{X^2}(X)+O(\sqrt X)$. A square-root bound with $X^\epsilon$ loss at **this single moving cutoff** would suffice, and is equivalent to that bound for $W$. The proven uniform range $y\le(\log X)^2$ does not reach $X^2$. The sign argument does not rule out the moving cutoff since it fixes $y$ while integrating over all $X$.

These are written arguments. The new cutoff obstruction and error estimate are not formalized in Lean.
