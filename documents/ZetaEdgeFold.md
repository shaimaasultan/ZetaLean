# E2 under reciprocal folding and successive refinement

[Lean module](../lean/ZetaEdgeFold.lean) · [Numerical test](../script/check_edge_fold.py) · [Edge correlations](ZetaEdgeCorrelation.md) · [Checklist](LEAN_CHECKLIST.md)

**E2 remains open for the von Mangoldt weights.** The geometry gives an exact signed recurrence. A constant-channel example in Lean shows why composition and reciprocal symmetry alone do not determine the cross-term sign. The estimates below identify how much extra arithmetic information would suffice.

## The two kinds of composition

Fix $h=1/(2\pi)$, $b=e^{-h/2}$ and $q=b^4=e^{-2h}$. Let $V$ be the complete prime-power edge and $R_h$ the residual. Write $E_n(F)=\int_0^1|F(h(n+r))|^2\,dr$. From the [fixed-width split](ZetaEdgeCorrelation.md),

$$
C_n=I_n-O_n=E_n(V)-D_n .
$$

E2 asks for $C_n\le0$ eventually. Its implication to RH uses no diagonal growth hypothesis.

Normalize the four-cell difference by $U(t)=(V(t+4h)-qV(t))/(1-q)$. The reciprocal identity $R_h(t)=bV(t-h)-V(t)$ gives

$$
b^3R_h(t+h)+b^2R_h(t+2h)+bR_h(t+3h)+R_h(t+4h)=-(1-q)U(t).
$$

This weighted block telescopes. The original five-term refinement uses **equal** weights before applying the two flank operators. In the notation of [FullPowers](FullPowers.md), `input_composition` proves

$$
R_{4h}=L_{2h}L_h\left(-\frac{1-q}{4}U(\,\cdot-h)+\mathrm{inside}_h\right).
$$

Dropping the interior correction would change the refinement. The two steps $h\to2h\to4h$ above change the kernel width. The four-cell and eight-cell translations below keep $h$ fixed, as required for E2.

## Exact cancellation at fixed width

Since $V(t+4h)=qV(t)+(1-q)U(t)$, the exact squared norm of this combination gives

$$
E_{n+4}(V)=qE_n(V)+(1-q)E_n(U)-q(1-q)E_n(V-U).
$$

Define the surplus

$$
S_n=D_{n+4}-qD_n-(1-q)E_n(U)+q(1-q)E_n(V-U).
$$

The final term retains the cancellation lost in a convex upper bound. Lean verifies

$$
C_{n+4}=q C_n-S_n,\qquad
C_{n+8}=q^2 C_n-(qS_n+S_{n+4}).
$$

In particular, the **exact** next sign requires only $S_n\ge qC_n$. A negative $S_n$ is compatible with E2. Uniform eventual $S_n\ge\delta>0$ suffices without a seed condition. More generally, `e2_of_two_steps` only requires

$$
\exists\delta>0,\quad qS_n+S_{n+4}\ge\delta
\quad\text{for every sufficiently large }n.
$$

A positive endpoint forces every earlier endpoint in that progression to be positive and larger by at least $\delta$ per step. Each progression has a finite starting value, so positivity cannot continue indefinitely. The Lean proof covers both parities and all eight residue classes. This is a sufficient condition. The arithmetic lower bound remains unproved.

## Why a positive surplus is difficult

Lean proves `slack_iff_of_increment` and `paired_iff_of_increment` under the explicit hypothesis $D_{n+4}-qD_n\to+\infty$. In the converse direction RH gives bounded $E_n(V)$, so the diagonal increment eventually dominates the change in energy. RH is used only for the converse.

Here is a written derivation of the increment hypothesis independent of RH. Put $T=nh$, $a=e^{h/2}$ and $F(u)=aK_h(u)-K_h(u+h)$ using the normalized triangular kernel. At fixed $t=T+hr$, the diagonal over primes integrates
$(\log x)x^{-1}F(t-\log x)^2$ against $d\theta(x)$. Its total variation is $O_h(Te^{-T})$ on its compact support. The [unconditional Chebyshev bounds of Broadbent et al.](https://arxiv.org/abs/2002.11068) with error $O(x/\log^3 x)$ and partial summation give an $O_h(T^{-2})$ error on replacing $d\theta$ by $dx$. The $O_h(Te^{T/2})$ higher powers each cost $O_h(T^2e^{-T})$. Substituting $u=t-\log x$ and averaging in $r$ gives

$$
D_n=(T+h/2)\int F^2-\int uF(u)^2\,du+O_h(T^{-2}).
$$

As $\int K_h^2=2/(3h)$ and $\int K_h(u)K_h(u+h)\,du=1/(6h)$, the slope in $n$ is $\kappa=[2(a^2+1)-a]/3>0$. Thus $D_{n+4}-qD_n=(1-q)\kappa n+O_h(1)$. This calculation is outside Lean. It shows why the paired test, though convenient for computation, still carries the full difficulty of RH.

## What the geometry cannot force

**Lean comparison.** Two identical constant mass channels each give $V_h=e^{h/2}-1$ and $R_h=2-\mathrm{middle}(h)$. Theorems `flat_reciprocal`, `flat_step` and `flat_composition` verify the same reciprocal, single-step and composed laws. Yet the two-channel cross term is $2(e^{h/2}-1)^2>0$ on every cell. This tests the identities alone.

**Written comparison on the prime-power support.** The following stronger test preserves every location and changes the weights slightly. Select every fifth sufficiently large cell, so their log supports $[T-h,T+3h]$ are disjoint. On each such cell change only the prime weights with log coordinates in $[T-3h/4,T-h/2]$ by the common factor $1\pm T^{-3}$. All weights stay positive and one fixed modified input is used for every refinement.

For $0\le r\le1/8$ the selected primes contribute only through the positive tent, bounded below there by $a/(8h)$ before the arithmetic weights. The same unconditional prime estimate gives total selected weight $\sum (\log p)/\sqrt p\gg_h e^{T/2}$. Let $W$ be the change for the plus sign. Then $E_n(W)\gg_h e^T T^{-6}$. By the parallelogram identity the mean of $E_n(V+W)$ and $E_n(V-W)$ equals $E_n(V)+E_n(W)$. Choose the sign with larger energy independently on each disjoint window. The modified diagonal remains $O_h(T)$ because the squared multipliers are bounded. Hence the modified signed sum is positive on infinitely many cells. The reciprocal and refinement laws still hold by linearity of the kernel identities. This construction changes the von Mangoldt weights, so it does not disprove E2 for the actual distribution.

## Numerical check

Run `python script/check_edge_fold.py`. The program sums piecewise-linear edge profiles and integrates their squares between knots. It checks the first 52 cells against the direct pair matrix and checks the recurrence for 88 transitions among 92 cells.

| $n$ | $C_{n+4}$ | $D_{n+4}-qD_n$ | $(1-q)E_n(U)$ | $q(1-q)E_n(V-U)$ | $S_n$ |
|---:|---:|---:|---:|---:|---:|
| 7 | −0.103 | 3.729 | 52.558 | 45.692 | −3.137 |
| 20 | −23.220 | 11.882 | 19.356 | 19.286 | 11.812 |
| 40 | −44.756 | 14.914 | 38.867 | 41.501 | 17.547 |
| 80 | −89.290 | 28.442 | 22.810 | 23.303 | 28.936 |

Discarding the loss made 72 of 88 surpluses negative. Keeping it left just $n=7$ negative. All 84 paired surpluses were positive, with minimum about $0.102912$ at $n=3$. These are finite floating-point checks. They give no uniform lower bound for later cells.
