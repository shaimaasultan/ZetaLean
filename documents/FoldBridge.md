# What the folding papers supply for the two residues

Sources in C:/Gravity/zeta_folding_critical_line are ZETA_FOLDING_ALL_RESULTS.pdf (especially pp. 5–6 and 10–11) and RIEMANN_CYCLE_HYPOTHESIS.pdf (pp. 1–3). The latter also appears as chapter 5 of the collection.

## One exact fold measurement for both tests

For a strip zero $\rho=\beta+i\gamma$, let $p,q$ be the two residues at that same pole for the [centered construction](TwoResidues.md), at lattice offsets 0 and 4. Here $p\ne0$ and $q/p=\cosh(4(\rho-1/2))$. The paper's H1 gives

$$F(s)=|\sin(\pi s/2)|^2-|\cos(\pi s/2)|^2=\sin(\pi(\Re s-1/2)).$$

In the strip this vanishes exactly at the midpoint. [FoldBridge.lean](../lean/FoldBridge.lean) proves

$$F(\rho)=0\iff \Im(q\bar p)=0\ \land\ |q|\le |p|,$$
$$\max\{|\Im(q\bar p)|, |q|^2-|p|^2\}\ \ge\ \tfrac12 |p|^2 F(\rho)^2.$$

The estimate uses $|\sin(\pi d)|\le\pi|d|\le|\sinh(4d)|$ for $d=\beta-1/2$. It works even at $4\gamma\in\pi\mathbb Z$, where the phase test alone is silent. A signed sum of $F$ loses the information because reflected zeros have opposite gaps. H1 supplies no implication from $\zeta(\rho)=0$ to $F(\rho)=0$.

## Where the horizontal well can fail

Put $V_t(v)=|\xi(1/2+v+it)|^2$ for $0<v<1/2$. The Lean theorem right_well_suffices proves that $V'_t(v)>0$ everywhere here would force both tests. A zero gives a stationary minimum, and reflection covers the left half. The sign remains a hypothesis.

Away from zeros, $V'_t/(2V_t)=\Re(\xi'/\xi)$. In the [paired product](FirstPair.md#2-bounds-for-the-actual-completed-logarithmic-derivative), group by conjugate quartets before taking limits. At ordinate $\gamma$ the reflected pair with coordinates $1/2\pm d$, $d>0$, contributes per unit multiplicity, with $y=t-\gamma$,

$$\frac{v-d}{(v-d)^2+y^2}+\frac{v+d}{(v+d)^2+y^2}
=\frac{2v(v^2+y^2-d^2)}{((v-d)^2+y^2)((v+d)^2+y^2)}.$$

Lean checks this algebra and the exact negative region $v^2+y^2<d^2$. A single centered zero contributes $v/(v^2+y^2)>0$. Thus terms at distance $|t-\gamma|\ge 1/2$ cannot cause a negative slope. The sum argument uses the written factorization, separate from the Lean calculation. At $t=\gamma$ the split term tends to $-\infty$ as $v$ approaches $d$ from below. The other zeros give a locally bounded remainder after all copies of that pole are removed.

## A precise test for the missing estimate

One can relax the demand for a pointwise sign to a local integral bound. This is a written reduction. On any compact rectangle $K$ inside the right half-strip with zero-free boundary set

$$B(s)=\max(0,-\Re(\xi'(s)/\xi(s))),\qquad
I_K(M)=\int_K \min(B(s),M)^2\,dA(s).$$

Values at the finitely many poles do not affect the integral. As $M\to\infty$,

$$I_K(M)=\frac{\pi}{2}\log M\sum_{\rho\in K}m_\rho^2+O_K(1),$$

where the sum runs over distinct zeros. Indeed, on a small disk about a zero of order $m$, write $s-\rho=r e^{i\theta}$. The negative part differs from $m\max(0,-\cos\theta)/r$ by a bounded amount by local analytic factorization. Truncation is 1-Lipschitz, so the squared error in the sense of the difference of squares is $O(1+1/r)$, integrable in area uniformly in $M$. The disk $r<m/M$ contributes $O(1)$. Outside that core the angular integral of the squared negative cosine is $\pi/2$ and the radial integral is $\int dr/r$. Sum over disjoint disks and use boundedness elsewhere.

Now use H1 on a symmetric rectangle $D$ compactly inside the full strip with zero-free boundary. Define the inward slope by

$$A(s)=\max(0,-F(s)\Re(\xi'(s)/\xi(s))).$$

The same proof gives

$$\int_D \min(A(s),M)^2\,dA(s)
=\frac{\pi}{2}\log M\sum_{\rho\in D}m_\rho^2 F(\rho)^2+O_D(1).$$

Indeed $F(s)-F(\rho)=O(r)$, so replacing the fold by its value at the pole costs only a bounded error before squaring. On the line the singularity is suppressed. Off the line the two signs select opposite semicircles with the same squared angular integral. Reflected zeros now add. The coefficient detects precisely the poles failing the combined test, including resonant poles.

Consequently it suffices to bound this folded integral by $o(\log M)$ for each fixed $D$ directly from the kernel. Such rectangles exhaust the strip. This estimate is **open and equivalent to excluding off-line zeros**. Smooth averages of the signed slope or finitely sampled positive curvature cannot establish it.

## Which cycle information would count

For positive ordinates through $T$ away from endpoints, count zeros with multiplicity both in the strip and on the line. Reflection gives

$$N(T)-N_{\rm line}(T)=2\sum_{0<\gamma\le T,\ \beta>1/2}m_\rho.$$

The left side counts failures of the combined residue test with multiplicity. A count of distinct sign changes misses even orders and counts an odd order only once. Equality of that count with the total would require simplicity as well. The cycle paper's average occupancy and its Gram phase $\theta(t)=k\pi$ do not determine the residue phase $4\gamma$ or exclude a split pair. Likewise a meeting of the real and negative imaginary parts can occur at a nonzero value. The missing assertion in the cycle's collapse step is precisely the location of each zero.
