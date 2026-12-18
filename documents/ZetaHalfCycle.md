# Half-cycle separation at $\pi$

[Lean proof](../lean/ZetaHalfCycle.lean) · [Full-cycle analysis](ZetaCycleSurplus.md) · [Numerical check](../script/check_wide_fold.py) · [Checklist](LEAN_CHECKLIST.md)

## Four half-cycles in the paired surplus

With $h=\pi/2$, moving two cells at fixed offset adds $\pi$ to $t$. Put $r=e^{-\pi/2}$ and $q=r^2=e^{-\pi}$. For the actual signed distinct-base correlation $C_n=E_n-G_n$, define $H_n=rC_n-C_{n+2}$. Lean proves

$$
S_n=rH_n+H_{n+2},\qquad
P_n=r^3H_n+r^2H_{n+2}+rH_{n+4}+H_{n+6}
    =q^2 C_n-C_{n+8}.
$$

This telescopes for arbitrary $C$. A positive lower bound for every late $H_n$ would suffice, but the target allows compensation between the four terms.

## Which phases flip?

For two modes with heights $\gamma_1,\gamma_2$, their relative phase changes by $e^{i\pi k}$ for $k=\gamma_1-\gamma_2$. Odd integer gaps give $-1$ and return to $+1$ after $2\pi$. Even integer gaps give $+1$ already at $\pi$. Noninteger gaps retain a general phase. No gap restriction on the zeta zeros is assumed.

For an odd integer gap take $B(t)=2\operatorname{Re}(z e^{ikt})$, where the complex coefficient $z$ allows unequal fixed amplitudes and arbitrary initial phase. Lean proves the sign reversal pointwise and after averaging over the unit offset. Thus an unweighted sum of the two translates cancels. The weighted sum is different. For $B_a(t)=e^{at}B(t)$, Lean proves

$$
rB_a(t)+B_a(t+\pi)=(r-e^{a\pi})B_a(t).
$$

The multiplier vanishes exactly at $a=-1/2$. For a cross term formed from modes $e^{(\rho_i-1/2)t}$ we have $a=\beta_1+\beta_2-1$. Reflected real parts give $a=0$, leaving multiplier $r-1$. This calculation tests an individual spectral term. It does not identify the complete arithmetic correlation with a sum of odd-gap terms.

For any sequence $c$ define $L(c)_n=q^2c_n-c_{n+8}$. If $c_{n+2}=-c_n$, then $L(c)_{n+2}=-L(c)_n$. Hence this component alone cannot give strictly positive surplus on both cells. This remains true after integrating the constant-amplitude beat over the cell.

## What the actual prime powers must supply

Set $U_n=C_n+C_{n+2}$ and $V_n=C_n-C_{n+2}$. These are sums and differences of translates. They need no assumption of periodicity. Lean proves the exact criterion

$$
P_n\ge\delta\ \text{and}\ P_{n+2}\ge\delta
\quad\Longleftrightarrow\quad L(U)_n\ge |L(V)_n|+2\delta.
$$

Indeed the two credits on the right are the sum and difference of $P_n,P_{n+2}$. The theorem `phase_iff` takes this equivalence to all sufficiently large cells. This is an exact restatement of the open E2-W paired target.

A second theorem, `sum_iff_rh`, isolates $U$ alone. An eventual upper bound $U_n\le B_\varepsilon e^{\varepsilon hn}$ for every $\varepsilon>0$ is equivalent to RH. The key inequality is

$$
C_n=U_n-E_{n+2}+G_{n+2}\le U_n+|G_{n+2}|.
$$

The shifted grouped energy already has a subexponential upper bound. The converse adds the two shifted bounds on $C$. Combining this result with the [diagonal increment hypothesis](ZetaCycleSurplus.md) gives `sum_forces_pairs` via RH. Neither the required upper bound nor the positive margin has been proved independently for the arithmetic sequence.

## Finite check

The script verifies all six available full surpluses and both paired surpluses against the half-cycle formulas. Selected values from the ten-cell computation follow.

| $n$ | $H_n$ | $U_n$ | $V_n$ |
|---:|---:|---:|---:|
| 0 | 7.438714 | −7.968762 | 7.091112 |
| 2 | 12.729718 | −21.824976 | 6.765101 |
| 4 | 17.716835 | −34.983521 | 6.393443 |
| 7 | 25.191453 | −53.998780 | 6.299775 |

All eight computed $H_n$ are positive. Two paired values are available at $n=0,1$. Checking $P_n$ and $P_{n+2}$ together would require more cells. These floating-point checks establish no eventual bound.
