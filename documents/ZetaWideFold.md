# Wide folding at $h=\pi/2$

[Lean module](../lean/ZetaWideFold.lean) · [Numerical check](../script/check_wide_fold.py) · [Four-cell recurrence](ZetaEdgeFold.md) · [Checklist](LEAN_CHECKLIST.md)

## The requested normalization

The four-cell translation is now exactly $4h=2\pi$. The reciprocal weight is $b=e^{-h/2}=e^{-\pi/4}$, so $q=b^4=e^{-\pi}\approx0.04321391826$ and $q^2=e^{-2\pi}$. In the existing calibration $h=1/(4a)$ the parameter is $a=1/(2\pi)$. The original choice $a=\pi/2$ gave the narrower width $1/(2\pi)$. Both tests use the same triangular kernel normalization.

## Why the old diagonal must change

Use the [edge summands](ZetaEdgeCorrelation.md) $f_i(t)$ for the complete von Mangoldt distribution. Write $D_n$ for the integral of the sum of their squares and $E_n$ for the integral of the square of their sum. Integrals use the unit cell coordinate $t=h(n+r)$, $0\le r\le1$. Since $3h>\log2$, the narrow-width proof eliminating every same-base cross product no longer applies. Define

$$
G_n=\int_0^1 \sum_{p\ {\rm prime}}
       \left(\sum_{k\ge1} f_{p^k}(h(n+r))\right)^2 dr.
$$

Lean expresses this by expanding the ordered pairs with equal least prime factor, including self-pairs. Every nonzero summand is a prime power. The quantity $G_n-D_n$ is the signed same-base correction. The original **distinct**-base bands remain unchanged in definition, evaluated at the wider width. In particular

$$
E_n=G_n+C_n,\qquad C_n=I_n-O_n .
$$

Theorem `active_card` bounds the number of simultaneous powers of a fixed prime by seven. Two active exponents differ by strictly less than seven because their log locations are separated by less than $3h<7\log2$. Reduction modulo seven is therefore injective within each active base. The earlier sparse-pair inequality gives $|G_n|\le7D_n$. This is a pointwise overlap argument integrated across a cell. The list of powers encountered anywhere in the cell can be longer.

Theorem `distinct_iff_rh` then proves that an eventual one-sided subexponential bound on $C_n$ is equivalent to RH. The correction is included in this proof. A direct substitution into the narrow-width formula would leave it out.

## Signed recurrence

Use $U(t)=(V(t+4h)-qV(t))/(1-q)$ with the actual edge $V$. Let $E_n(F)$ denote the cell energy of $F$. Set

$$
S_n=G_{n+4}-qG_n-(1-q)\big[E_n(U)-qE_n(V-U)\big].
$$

Theorems `wide_step` and `wide_pair` prove

$$
C_{n+4}=qC_n-S_n,\qquad C_{n+8}=q^2C_n-(qS_n+S_{n+4}).
$$

Thus a fixed positive lower bound on $S_n$ or $qS_n+S_{n+4}$ for all sufficiently large $n$ implies eventual $I_n\le O_n$ at this width, and hence RH. The lower bound remains open. The smaller $q$ reduces the coefficient of the old cell but does not control the new input or its correlation with the old edge.

## Numerical test

Run `python script/check_wide_fold.py`. The computation uses prime powers through $\lceil e^{12h}\rceil$ for cells 0–9. This exponential cutoff makes fewer cells accessible than in the narrow test. Piecewise-linear integration computes $D_n$ and $E_n$. For the same-base correction only primes below $e^{3h}$ can have overlapping powers. Direct ordered pair matrices independently check the first four cells. Both recurrence identities are checked on the available windows.

| $n$ | $D_n$ | $G_n-D_n$ | $E_n$ | $C_n$ |
|---:|---:|---:|---:|---:|
| 0 | 1.611611 | −0.195216 | 0.977569 | −0.438825 |
| 1 | 4.482618 | −0.087760 | 0.006265 | −4.388592 |
| 4 | 14.300971 | −0.004462 | 0.001470 | −14.295039 |
| 8 | 27.003403 | −0.000010 | 0.001542 | −27.001850 |
| 9 | 30.150690 | −0.000002 | 0.001411 | −30.149277 |

All ten $C_n$ were negative. The six single surpluses were positive, with minimum 14.276075. The two paired surpluses were 27.001031 at $n=0$ and 30.141082 at $n=1$. These floating-point results establish no eventual inequality.
