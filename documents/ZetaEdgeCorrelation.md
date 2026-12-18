# Fixed-width signed edge correlation

[Lean module](../lean/ZetaEdgeCorrelation.lean) · [Numerical test](../script/check_edge_correlation.py) · [Checklist](LEAN_CHECKLIST.md) · [Final implication](../lean/ZetaFinal.lean)

## The exact cell comparison

At $a=\pi/2$, `gamma_edge_width` gives $h=1/(2\pi)$ and `width_small` proves $3h<\log 2$. Put $T=nh$, $t=T+hr$ for $0\le r\le1$ and

$$
K_h(u)=\frac{\max(0,h-|u|)}{h^2},\qquad
f_i(t)=\frac{\Lambda(i)}{\sqrt i}
\left[e^{h/2}K_h(t-\log i)-K_h(t+h-\log i)\right].
$$

Only prime powers $i=p^k$, $k\ge1$, contribute, with $\Lambda(i)=\log p$. Lean uses a common finite cutoff strictly above $e^{T+3h}$. For each ordered pair define

$$
Q_n(i,j)=\int_0^1 f_i(T+hr) f_j(T+hr)\,dr.
$$

This integral keeps both cell boundaries. Replacing it with an integral over the real line would change the comparison. The energy contains every frequency at one fixed width, so the projected contraction and tail-transfer conjectures are unnecessary on this route.

## Proven support and signs

A nonzero term requires $t-h<\log i<t+2h$. Two active terms therefore satisfy $|\log i-\log j|<3h$. Different powers of the same prime have separation at least $\log 2$. Their product vanishes pointwise (`same_prime_disjoint`), even if $3h=\log2$.

For $\log j-\log i\ge2h$, simultaneous activity forces $\log i<t$ and $\log j>t+h$. The negative tent of $i$ and the positive tent of $j$ both vanish. The product is nonpositive. Exchanging indices gives the same conclusion in the other orientation (`pair_far`).

| Log separation | Contribution from distinct bases |
|---|---|
| Below $2h$ | Either sign |
| From $2h$ up to $3h$ | Nonpositive |
| At least $3h$ | Zero |

Let $D_n=\sum_iQ_n(i,i)$, let $I_n$ sum ordered distinct-base pairs below $2h$, and let $O_n$ be **minus** their sum at distances at least $2h$. Thus $O_n\ge0$. In Lean these are `diagMean` at the common cutoff, `band width n true` and `band width n false` in the `EdgeCorrelation` namespace. With $C_n=I_n-O_n$,

$$
E_n=\int_0^1 |V_h(T+hr)|^2\,dr=D_n+C_n .
$$

Theorems `diag_bound` and `diagonal_subexp` bound $D_n$ by a quadratic polynomial in $n$ at fixed $h$. Theorem `sparse_subexp` controls even the integral of the sum of absolute products for any selection of pairs with uniformly bounded incoming and outgoing degrees. This does not cover the dense set of pairs in the inner band.

## Exact remaining estimate

`edge_pair_iff_subexp` uses the nonnegative diagonal in one direction and its subexponential upper bound in the other. Applying the existing unconditional equivalence in [ZetaExplicit](../lean/ZetaExplicit.lean) gives `band_criterion`,

$$
\mathrm{RH}\iff
\forall\varepsilon>0\ \exists B_\varepsilon\ge0\
\forall n\text{ sufficiently large},\quad
I_n\le O_n+B_\varepsilon e^{\varepsilon nh}.
$$

Only an upper bound on $C_n$ is necessary. The simpler eventual sign $I_n\le O_n$ suffices (`sign_suffices`). The converse in `sign_iff_of_diag_growth` assumes $D_n\to+\infty$. It uses RH only in that converse to obtain bounded energy.

## How much cancellation follows without RH?

The estimates in this section are written mathematics, separate from the Lean results. Use the [unconditional Chebyshev bounds of Broadbent et al.](https://arxiv.org/abs/2002.11068) with $\theta(x)=x+O(x/\log^5 x)$. The same estimate holds for $\psi$ since the higher powers add $O(\sqrt x\log^2 x)$ by elementary counting.

**Size of the diagonal and outer band.** Restrict $r$ to $[0,1/8]$. Take primes with log coordinates in the two intervals

$$
J_1=[T-3h/4,T-h/2],\qquad
J_2=[T+8h/5,T+9h/5].
$$

On $J_1$ only the positive tent survives and its kernel factor is at least $e^{h/2}/(8h)$. On $J_2$ only the negative tent survives with absolute kernel factor at least $1/(5h)$. Every such cross pair is separated by at least $2h$. On either interval $\sum\log p\asymp_h e^T$ by the Chebyshev estimate, so the sum of absolute term sizes is at least a positive constant times $e^{T/2}$. All other outer pairs have the same weak sign. Integration yields $O_n\gg_h e^T$. The bound $\sum |f_i(t)|\ll_h e^{T/2}$ on the full support gives $O_n\ll_h e^T$.

Squaring just the terms on $J_1$ gives $D_n\gg_h T$, since $(\log p)^2/p\gg_h Te^{-T}\log p$. Conversely $\Lambda(i)^2/i\ll_h Te^{-T}\Lambda(i)$ throughout the support for large $T$. Summing gives $D_n\ll_h T$. This supplies the diagonal divergence in the written argument.

**Relative cancellation.** For $x$ in $[e^{t-h},e^{t+2h}]$ put
$g_t(x)=x^{-1/2}[e^{h/2}K_h(t-\log x)-K_h(t+h-\log x)]$.
The two integrals against $dx$ cancel by substituting $x=e^h y$ in the second one. The endpoints vanish and the total variation is $O_h(e^{-T/2})$, by rescaling $x=e^t y$ to a fixed interval. Partial summation against $d(\psi(x)-x)$ gives

$$
|V_h(t)|\ll_h e^{T/2}T^{-5},\qquad
-D_n\le C_n\ll_h e^T T^{-10},\qquad
\left|\frac{I_n}{O_n}-1\right|\ll_h T^{-10}.
$$

Thus the two large bands cancel to high relative accuracy. The allowed absolute error still grows faster than $e^{\varepsilon T}$ for $0<\varepsilon<1$. This estimate cannot settle A5.2. The remaining question is whether the inner band can exceed the outer credit by an exponentially growing amount on any subsequence.

## Finite check

Run `python script/check_edge_correlation.py` from the project root. The script uses two-point Gauss quadrature on each linear piece, where each product is quadratic. It compares the signed matrix sum with the energy computed directly and checks the support and sign rules. The following are floating-point results.

| $n$ | $D_n$ | $I_n$ | $O_n$ | $C_n$ | $E_n$ |
|---:|---:|---:|---:|---:|---:|
| 10 | 13.431 | 0.000 | 5.012 | −5.012 | 8.418 |
| 30 | 29.021 | −16.026 | 12.347 | −28.373 | 0.648 |
| 40 | 45.307 | 24.672 | 62.078 | −37.406 | 7.900 |
| 50 | 54.589 | 266.162 | 309.914 | −43.752 | 10.837 |

The signed sum was nonpositive in cells 1 through 52. The sign for arbitrarily large cells remains open.
