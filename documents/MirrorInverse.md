# The four Gaussian mirrors and the Möbius inverse

Use $W(X)=\sum_{n\ge1}\mu(n)\Phi(X/n)$ and the exact alternating cotangent average $\Phi$ from [HalfTransfer](HalfTransfer.md). Two unconditional bounds below concern a full mirror average and a partially corrected sum. Neither establishes the required estimate for $W$.

## 1. Which reflections act on the primes?

An origin-preserving reflection carrying all Gaussian primes onto themselves must permute the four primes of norm two, the vertices $\pm1\pm i$. This square has exactly four reflection axes. Conversely conjugation multiplied by a unit gives all four, and these preserve primality. Together with rotations by multiples of $\pi/2$ they give eight symmetries. Norm preservation alone does not imply grid preservation.

Even if affine reflections are initially admitted, a reflection in a line missing the origin, composed with its conjugate by the half-turn, would give a nonzero translation $h$ preserving the prime set. Then $h$ is a Gaussian integer by taking differences. For any Gaussian prime $z$, the translates $z+kN(z)h=z(1+k\bar z h)$ are composite for large positive integers $k$, a contradiction.

Every single orbit has constant norm. Consequently every term depending only on the norm, including the Möbius sign at that norm, is unchanged. Summing with opposite orientations cancels the entire radial term. To get cancellation between *different* norms we must also use multiplication.

## 2. A primitive odd lattice with a single axis term

Call $(a,b)$ primitive if $\gcd(|a|,|b|)=1$. Define

$$J(X)=\frac14\sum_{\substack{(a,b)\ \mathrm{primitive}\\a^2+b^2\ \mathrm{odd}}}W\left(\frac{X}{a^2+b^2}\right),\qquad
I(X)=\sum_{\substack{a>b>0,\ \gcd(a,b)=1\\a+b\ \mathrm{odd}}}W\left(\frac{X}{a^2+b^2}\right).$$

The odd norm condition removes the diagonals. Primitivity leaves only the four unit points on the axes. Each remaining orbit has eight points, whence

$$\boxed{J(X)=W(X)+2I(X).}$$

The series converge absolutely for fixed $X$. Indeed $\Phi(Y),W(Y)=O(Y^{3/2})$ at zero and $\sum_{(a,b)\ne(0,0)}(a^2+b^2)^{-3/2}$ converges.

Let $b(n)$ count primitive odd representations of $n$ divided by four. Unique factorization in the Gaussian integers gives $b(1)=1$. A prime $p\equiv3\bmod4$ dividing a norm divides both coordinates, so $b(p^e)=0$ for $e>0$. The same count is zero at 2 by construction. At a split prime $p\equiv1\bmod4$ all $e$ factors must be taken from just one of the two conjugate classes, otherwise $p$ divides both coordinates. Hence $b(p^e)=2$ for $e>0$, and choices for distinct primes are independent. This uses the split and inert distinction from [Proposition 25](PrimeMirror.md).

Insert the inverse sum for $W$ and group by the product of the indices. The coefficients are $c=b*\mu$ under Dirichlet convolution. They are multiplicative. At a prime power the subtraction is $b(p^e)-b(p^{e-1})$. Thus $c$ vanishes on nonsquarefree integers and

| Prime | $2$ | $p\equiv1\bmod4$ | $p\equiv3\bmod4$ |
|---|---:|---:|---:|
| $c(p)$ | $-1$ | $+1$ | $-1$ |
| $\mu(p)$ | $-1$ | $-1$ | $-1$ |

Let $\chi$ be the real character modulo four, with values $0,1,0,-1$ in residue order. Then

$$J(X)=\sum_{n\ge1}\mu(n)^2\chi(n)\left[\Phi(X/n)-\Phi(X/(2n))\right].$$

## 3. Exact square-root cancellation for the full average

The partial sums of $\chi$ have absolute value at most one. Expanding the squarefree indicator gives

$$\left|\sum_{n\le Y}\mu(n)^2\chi(n)\right|
=\left|\sum_{d\le\sqrt Y}\mu(d)\chi(d)^2\sum_{k\le Y/d^2}\chi(k)\right|\le\sqrt Y.$$

We need control of the derivative of the actual smooth weight. The Mellin formula of [HalfTransfer §1](HalfTransfer.md) yields $|Y\Phi'(Y)|\ll Y^{1/4}$ for $Y\ge1$ and $\ll Y^{5/4}$ for $0<Y\le1$ by inversion on the respective vertical lines. Differentiation inserts a factor $w$, harmless under the exponential decay proved there. Consequently $\int_0^\infty|\Phi'(u)|u^{-1/2}du<\infty$. Partial summation bounds the first weighted sum by

$$\int_1^\infty \sqrt y\,|\Phi'(X/y)|Xy^{-2}dy
\le\sqrt X\int_0^\infty|\Phi'(u)|u^{-1/2}du.$$

Apply the same estimate at $X/2$. This proves $J(X)=O(\sqrt X)$ unconditionally for every $X>0$. It also gives $J(X)\ll_\delta X^{1/2+\delta}$ for $0<\delta<1/2$ by using $J(X)=O(X^{3/2})$ near zero.

## 4. Restoring the actual signs at a growing set of primes

Let $r_y(n)$ count the distinct split primes $p\le y$ dividing $n$, and put

$$W_y(X)=\sum_{n\ge1}c(n)(-1)^{r_y(n)}\Phi(X/n).$$

This agrees term by term with the desired sum whenever $n$ has no split prime above $y$ (and also when it has an even number of such distinct primes). No terms with large prime factors are discarded.

At each corrected prime replace $1+z$ by $1-z$ via the factor $(1-z)/(1+z)=1+2\sum_{k\ge1}(-1)^kz^k$. Thus $W_y(X)=\sum_d h_y(d)J(X/d)$ with $h_y$ multiplicative, supported on products of the corrected primes, $h_y(p^k)=2(-1)^k$ there for $k>0$. All rearrangements at fixed $X,y$ converge absolutely by the small-argument bounds. With $\sigma=1/2+\delta$,

$$|W_y(X)|\ll_\delta X^\sigma\prod_{\substack{p\le y\\p\equiv1\ (4)}}\left(1+\frac{2}{p^\sigma-1}\right)
\le C_\delta X^\sigma\exp(C_\delta y^{1/2-\delta}).$$

The last inequality just sums $n^{-\sigma}$ over integers up to $y$. Therefore, uniformly for $2\le y\le(\log X)^2$ and each $\epsilon>0$, choose $0<\delta<\min(\epsilon,1/2)$. The extra exponential has logarithm $O_\delta((\log X)^{1-2\delta})=o(\log X)$, proving

$$\boxed{|W_y(X)|\ll_\epsilon X^{1/2+\epsilon}.}$$

This bound does not justify passing to $y=\infty$ with the same constant at fixed $X$. For example, a prime $p>y$ congruent to 1 modulo 4 still carries the opposite sign.

## 5. Where the missing residues went

For $\Re w>1$, the multiplier taking $W$ to $J$ is

$$\sum_n b(n)n^{-w}=\prod_{p\equiv1\ (4)}\frac{1+p^{-w}}{1-p^{-w}}
=\frac{\zeta(w)L(w,\chi)}{(1+2^{-w})\zeta(2w)}.$$

The Euler factors give the equality directly. The right side continues to $\Re w>1/2$ away from 1, since the bounded character sums give continuation of $L(w,\chi)$ there and $\zeta(2w)$ is nonzero. The factor $\zeta(w)$ removes every hypothetical off-line residue of $\widehat W$ in the right half-strip. Correcting finitely many split primes multiplies this by factors holomorphic and nonzero there. For each fixed cutoff those missing residues stay absent.

There is an exact expression for what remains. Let $r(n)$ count all distinct split primes dividing $n$. Since $\mu(n)=c(n)(-1)^{r(n)}$,

$$W(X)-W_y(X)=-2\sum_{r(n)-r_y(n)\ {\rm odd}} c(n)(-1)^{r_y(n)}\Phi(X/n).$$

An $O_\epsilon(X^{1/2+\epsilon})$ bound on this last sum at $y=(\log X)^2$ would finish the requested transfer. Equivalently at $y=0$ it is the open-sector term $I$ in section 2, with the factor $-2$ outside. The mirrors give equal orbit weights and leave this parity unchanged. No bound of the required strength for that remainder has been established.

[MirrorInverse.lean](../lean/MirrorInverse.lean) checks the four norm identities, local coefficient subtraction, parity, finite character estimate, sign correction and scalar separation inequality. The analytic proof and Gaussian representation count above are written arguments. [check_mirror_inverse.py](../script/check_mirror_inverse.py) independently compares the lattice count, its Möbius convolution and the two sign formulas through 100,000. That check is supplementary.
