# The two residues on the fixed centered lattice

The two desired statements at every pole remain open. The exact tests below are for the same pole at $x=1/2$ and $x=9/2$, with offsets $0,4$. They do not compare sums over different poles.

## 1. What the residue calculation gives

Write $\rho=1/2+d+i\gamma$, $W(s)=-\tfrac12\exp(1-\cos(\tfrac\pi2(s-1/2)))$. Let $P,Q$ be the residues of the [centered integrand](../lean/CenteredWave.lean) at those two offsets. Since $\xi'/\xi$ has residue $m_\rho>0$,

$$
P=m_\rho W(\rho)\ne0,\qquad Q=P\cosh(4d+4i\gamma).
$$

Put $D=\sinh(4d)$ and $Y=\sin(4\gamma)$. Expanding the hyperbolic cosine gives

$$
\Im(Q\overline P)=|P|^2DY,\qquad
|Q|^2-|P|^2=|P|^2(D^2-Y^2).
$$

Hence the phase equality holds precisely when $d=0$ or $4\gamma\in\pi\mathbb Z$. The amplitude inequality holds precisely when $|D|\le |Y|$. At a resonant height with $d\ne0$ the phase is zero but the amplitude inequality fails strictly. Away from resonance a noncentral pole fails the phase test. More quantitatively,

$$
\max\{|\Im(Q\overline P)|,\ |Q|^2-|P|^2\}\ \ge\ \tfrac12 |P|^2 D^2 .
$$

Indeed either $|Y|\ge |D|/2$ or $D^2-Y^2\ge 3D^2/4$. This shows why small numerical errors in the two tests cannot establish exact equality. The [Lean file](../lean/TwoResidues.lean) treats actual residues, with no simplicity hypothesis.

## 2. Attempts to prove the properties directly

**Reflection.** The functional equation sends $\rho$ to $1-\rho$, preserving multiplicity. Both $W$ and the standing wave are unchanged there. Thus the two reflected residue pairs agree, regardless of $d$. Conjugation sends the pair to its complex conjugate. Summing over conjugates cancels the phase errors even when the individual errors are nonzero. Identifying the two transformations at a pole would require $1-\rho=\bar\rho$, exactly the missing midpoint claim.

**Amplitude.** A global proof of $|Q|\le|P|$ would already imply

$$
|\Re\rho-1/2|\le\frac{\log(1+\sqrt2)}4\approx0.2203434
$$

because $|Y|\le1$. The pole residue and cotangent calibration cannot yield this by shrinking both coefficients equally. Dividing through by $|P|^2$ removes them.

**Why symmetry alone is insufficient.** For a symbolic off-line point $w$, the polynomial with roots $w,1-w,\bar w,1-\bar w$ is real under conjugation and unchanged by $s\mapsto1-s$. Its logarithmic derivative has positive unit residues at the four distinct roots. Apply the same $W$ and same two-node calculation. At $d=1/4,\ \gamma=k\pi/4$ with positive integer $k$ the phase test passes and amplitude fails. At $d=1/8,\ \gamma=(2k+1)\pi/8$ the amplitude passes since $\sinh(1/2)<1$, while phase fails. These are tests of the proposed symmetry inference only. They are not proposed zeros of zeta.

## 3. An unconditional partial amplitude result for actual zeros

This section is a written deduction from classical zero statistics. No novelty is claimed. Use positive ordinates up to $T$ with multiplicity, total $N(T)\asymp T\log T$. The following two estimates are stated in [Ford and Zaharescu, pp. 2 and 7, including Lemma 2](https://arxiv.org/pdf/math/0405459).

* Selberg's density bound and reflection give a fraction $O(T^{-\eta/4})$ with $|d|\ge\eta$ for $0<\eta<1/2$.
* Fujii's unconditional discrepancy bound for the fractional parts of $\alpha\gamma$, fixed $\alpha=4/\pi$, is $O(\log\log T/\log T)$. Thus the fraction at distance at most $\delta$ from an integer is at most $2\delta+O(\log\log T/\log T)$ for $0\le\delta\le1/2$.

Choose $\eta=8\log\log T/\log T$ for sufficiently large $T$. The first exceptional fraction is $O((\log T)^{-2})$. On the remaining zeros, $|D|\le\sinh(4\eta)\le 8\eta$ eventually. If amplitude fails then $|Y|<8\eta$. The sine chord inequality $|\sin\pi v|\ge2\,\operatorname{dist}(v,\mathbb Z)$ puts $4\gamma/\pi$ within $4\eta$ of an integer. The second estimate now proves

$$
\frac{\#\{\rho:0<\gamma\le T,\ |Q|>|P|\}}{N(T)}
\ll\frac{\log\log T}{\log T}.
$$

The bound applies to actual residues of this fixed weight. It gives density one for amplitude, without excluding all failures. On the same nonexceptional set $|\Im(Q\overline P)|/|P|^2\le8\eta$, which is a bound on size, not an exact phase identity.

The exact phase test has a different implication. The fraction of resonant heights is $O(\log\log T/\log T)$ by the discrepancy estimate. Thus a proof of phase equality everywhere would put a density-one fraction of the zeros **exactly** on the line, leaving only possible resonant exceptions. The amplitude estimate above does not eliminate such exceptions.

## Status

The full conjunction is equivalent to RH. The missing result is a zeta-specific reason for *individual* nonresonant poles to have zero phase error and for *every* resonant pole to satisfy the amplitude bound. Neither a conjugate-pair identity nor a density estimate provides that result.
