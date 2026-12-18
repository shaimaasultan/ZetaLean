# E2-W and the full-cycle surplus

[Lean proof](../lean/ZetaCycleSurplus.lean) · [Wide folding](ZetaWideFold.md) · [Checklist](LEAN_CHECKLIST.md)

## What the cycle fixes

Take $h=\pi/2$ and $q=e^{-2h}=e^{-\pi}$. One full $2\pi$ translation advances **four** cells. Pairing two translations advances eight cells, so the old cell receives weight $q^2=e^{-2\pi}$.

Write $E_n$ for the complete prime-power edge energy, $G_n$ for the energy grouped by prime base, $D_n$ for the sum of individual squares and $C_n=E_n-G_n$ for the ordered distinct-base contribution. Define $\Delta X_n=X_{n+8}-q^2X_n$. Applying the [single-cycle recurrence](ZetaWideFold.md) twice gives

$$
P_n=qS_n+S_{n+4}=q^2 C_n-C_{n+8}=\Delta G_n-\Delta E_n.
$$

The target is **one** $\delta>0$ that works for every sufficiently large $n$, across all eight residue classes. The theorem `paired_rh` deduces RH from this target via eventual outer dominance.

## Removing the same-base correction

If distinct powers $p^j,p^k$ contribute simultaneously, their log separation is $|j-k|\log p<3h$. Thus $p<e^{3h}$. At most seven powers per base are active at a point. Set $M=7(\lfloor e^{3h}\rfloor+1)$ and $A=(e^{h/2}+1)/h$. On cell $n$, every such term has magnitude at most $3hA e^{-(nh-h)/2}$ because its index exceeds $e^{nh-h}$. Bounding the ordered products and integrating over the unit offset gives the Lean estimate `correction`

$$
|G_n-D_n|\le R_n=M^2(3hA)^2 e^{h-nh}.
$$

Consequently $|P_n-(\Delta D_n-\Delta E_n)|\le R_{n+8}+q^2R_n\to0$. The theorem `bare_iff` proves unconditionally that the following criterion is equivalent to uniform eventual positivity of $P_n$.

$$
\exists\delta>0,\quad
E_{n+8}-e^{-2\pi}E_n\le D_{n+8}-e^{-2\pi}D_n-\delta
\quad\text{for every sufficiently large }n.
$$

The margin may be halved when passing between the two versions. All prime powers remain in $E_n$ and $D_n$.

## Why the folding rules leave a sign undetermined

The [constant comparison channels](../lean/ZetaEdgeFold.lean) satisfy the reciprocal identity and both refinement compositions at every width. Two identical channels give a constant positive cross term $C=2(e^{h/2}-1)^2$. Lean proves `flat_paired_negative`, namely $P_n=(e^{-2\pi}-1)C<0$ for every $n$. This tests only the geometric identities. Actual von Mangoldt weights have additional arithmetic structure.

Even keeping the prime-power locations leaves freedom if the weights can vary. Here is a separate written comparison. Choose large cells $n$ spaced 16 apart and put $T=nh$. In each cell multiply only the prime weights with $\log p\in[T-3h/4,T-h/2]$ by $1\pm T^{-3}$, choosing one sign per cell. All weights remain positive. For offsets $0\le r\le1/8$ the first tent is at least $1/(8h)$ and the shifted tent is zero. By the prime number theorem the unsigned perturbation has cell norm at least a constant times $e^{T/2}T^{-3}$. The parallelogram identity allows a sign with $E_n\gg e^T T^{-6}$. The windows $[T-h,T+3h]$ are disjoint so these choices are simultaneous. The seven-term bound and the diagonal estimate below give $G_n=O(T)$ even after perturbation. Thus $C_n>0$ infinitely often, which rules out eventual uniform positive paired surplus by the same eight-step recurrence. This example changes the weights and makes no claim about the true primes.

## Status of the arithmetic estimate

Lean proves `paired_iff` under the single hypothesis $\Delta D_n\to+\infty$. In the reverse implication RH supplies a uniform upper bound for $E_n$ from the existing contour results. Then $\Delta G_n=\Delta D_n+o(1)$ forces $P_n\to+\infty$ in the written argument. Lean extracts the eventual margin $1$.

The diagonal hypothesis follows on paper from the [partial summation argument](ZetaEdgeFold.md) using [Broadbent et al. on the Chebyshev function](https://arxiv.org/abs/2002.11068). That calculation uses only individual squares and holds at this fixed width regardless of overlaps. With $a=e^{h/2}$,

$$
D_n=\kappa n+O_h(1),\qquad
\kappa=\frac{2(a^2+1)-a}{3},\qquad
\Delta D_n=(1-e^{-2\pi})\kappa n+O_h(1).
$$

This diagonal asymptotic remains outside Lean. Together with it the paired target is equivalent to RH. The missing independent estimate concerns $\Delta E_n$. For example, a bound $\Delta E_n\le ((1-e^{-2\pi})\kappa-\varepsilon)n$ eventually for some $\varepsilon>0$ would suffice. The [two computed pairs](ZetaWideFold.md) cannot settle that bound.
