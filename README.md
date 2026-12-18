# Theorem 11 and critical-line zeta zeros

The project stores Lean sources in `lean/`, Python checks in `script/`, and Markdown and PDF documents in `documents/`. Run `lake build` and Python commands from the repository root.

This repository was split from [Unfolding and torus geometry](https://github.com/shaimaasultan/Unfolding-and-torus-geometry) (folder `unfolding/ZetaLean`), with its history.

This Lean 4 project follows Shaimaa Said Soltan’s *Unfolding and torus geometry*, pages 21–26, and the companion Python program. The original development is in [ZetaLean.lean](lean/ZetaLean.lean) under namespace Theorem11.

[NormalizedEnergy.lean](lean/NormalizedEnergy.lean) proves the translated-cell energy criterion under explicit strip and summability hypotheses. The [complete remainder analysis](documents/NormalizedEnergy.md) describes the unresolved arithmetic bound and finite checks.

[ArithmeticGrowth.lean](lean/ArithmeticGrowth.lean) defines the arithmetic prime-power sum, verifies the pole cancellation, and proves the exact growth rate and subexponential criterion under the stated contour inputs. See [ArithmeticEnergy.md](documents/ArithmeticEnergy.md) for the remaining assumptions and the reduction to primes.

[PrimeRefinement.lean](lean/PrimeRefinement.lean) proves the exact successive refinement identities for primes and verifies the two-scale cancellation. The [analysis and numerical check](documents/PrimeRefinement.md) describe the inverse recurrence and the remaining arithmetic estimate.

[PrimeCrossTerms.lean](lean/PrimeCrossTerms.lean) separates the diagonal and both signs of distinct prime pairs. It reduces dominance to a three-point mean-square bound for the fine prime sum and gives a counterexample to dominance from the averaging laws alone. The [analysis and numerical check](documents/PrimeCrossTerms.md) explain why proving this sign for the full prime sequence remains open.

[PrimeJoint.lean](lean/PrimeJoint.lean) bounds the three translated sums using four overlapping fine-cell energies. The [analysis and numerical check](documents/PrimeJoint.md) distinguish the unconditional bound from the conditional equivalence with RH.

[PrimeCorrelation.lean](lean/PrimeCorrelation.lean) factors the residual into two differences that each cancel the pole. The [correlation analysis](documents/PrimeCorrelation.md) gives the exact threshold for dominance and shows which terms telescope under reversal.

[PrimeSingle.lean](lean/PrimeSingle.lean) proves the single-function test implies subexponential energy and verifies its conditional relationship to RH. [The analysis](documents/PrimeSingle.md) explains the surviving spectral coefficients, the separate assumptions for each implication and the limits of reciprocal symmetry.

[PrimeScale.lean](lean/PrimeScale.lean) proves the exact three-scale composition, a weighted mean-square comparison under coarsening and a full-prime counterexample to universal same-window decrease under refinement. See the [derivation and numerical checks](documents/PrimeScale.md).

[PrimeLoss.lean](lean/PrimeLoss.lean) sums the weighted squared differences for arbitrary refinement depth. The [analysis and numerical checks](documents/PrimeLoss.md) show why a loss fraction tending to one can coexist with a remainder above the target.

[PrimeShift.lean](lean/PrimeShift.lean) separates the shared and newly entering energies in successive cells. [GammaCells.lean](lean/GammaCells.lean) uses the original half-angle inverse to determine the shared coefficient. The [analysis and numerical checks](documents/GammaCells.md) give one-step and weighted sufficient conditions for eventual dominance.

[PrimeCycles.lean](lean/PrimeCycles.lean) expresses the two entering prime energies through the integer cycles by Parseval's identity. The [cycle analysis](documents/PrimeCycles.md) estimates the high frequencies and identifies the remaining finite sums.

[PrimeFold.lean](lean/PrimeFold.lean) proves the principal complex fold and the exact low-frequency identity for the two prime cells. See the [fold analysis](documents/PrimeFold.md) for the folded sign criterion, simultaneous refinement, an exact calibrated counterexample at cell zero, midpoint sign changes and relative alignment of incoming and retained prime coefficients. The written proof uses the unconditional prime number theorem. Lean checks the split and the implication from scaled limits. The rate required for eventual contraction remains open.

[PrimeError.lean](lean/PrimeError.lean) factors the signed prime error over three dyadic scales and proves the weighted endpoint identity. The [three-scale analysis](documents/PrimeError.md) gives the endpoint energy equivalence, the analytical prime-square obstruction and the projected contraction test.

For every real t > 0, **zeta_lattice_iff** proves that ζ(1/2 + it) = 0 exactly when there is a unique a in (0, π) satisfying all three equations

    Γ(a) = t,     C(Γ(a)) = 0,     D(Γ(a)) = 0.

The map reaches every positive height. The two balance equations select the zero heights. The letter a here always denotes the lattice parameter.

| Source | Lean results | Meaning |
| --- | --- | --- |
| §17.5 (17.9), §17.8 (17.21) | decreasing, height_pos, principal_mem, roundtrip, inverse, unique_parameter | Γ(a) = cot(a/2)(cot(a/2)+1) decreases strictly and bijectively from (0, π) onto the positive reals. |
| parameters_from_height | stable_root | The PDF root (√(1+4t)−1)/2 equals t/(√(t+1/4)+1/2). The positive arguments of atan2(1,c) give arctan(1/c). |
| Page 26 (17.22) | periodic, branches, excluded_branch | All integer shifts by 2π preserve height. The second root gives the same height with cotangent below −1. |
| §17.6 (17.16), eta_residual | eta_zero_iff, strip_balance, balance, residual | For Re(s) < 1 the norm of 2^(1−s) exceeds 1. Thus the product (1−2^(1−s))ζ(s) vanishes exactly when ζ(s) does. C and D are the real part and negative imaginary part of this product on the line. |
| scan_zeros | bracket | For a positive interval, continuity, opposite endpoint signs or an endpoint zero, and a link from test zeros to zeta zeros imply a balanced parameter in that height range. |

The development uses the product in the Python code directly. It does not establish convergence of the alternating series in (17.15), certify numerical Hardy Z evaluations, or prove completeness of the scan. Lean uses a total reciprocal for cotangent. The principal interval avoids poles, and the positive-height results exclude them.

## Lean proof checklist

[AnalyticInputs.lean](lean/AnalyticInputs.lean) proves analytic input A1 without hypotheses: every nontrivial zero lies in the open strip 0 < Re s < 1, and the actual order of vanishing of ζ at each zero is a positive integer. **contour_of_inputs** reduces `ContourData` for these multiplicities to the summability A2 and the contour remainder A3. Step A2.1, **zeta_lower_bound**, proves |ζ(s)| ≥ 2 − π²/6 > 0 for Re s ≥ 2.

[ZetaGrowth.lean](lean/ZetaGrowth.lean) proves step A2.2 without hypotheses. A closed-form trapezoid rule for x^(−s) on [n, n+1] continues ζ to Re s > −1, and **zeta_growth** gives |ζ(s)| ≤ C(1+|t|)² for −1 + δ ≤ Re s ≤ 5 and |t| ≥ 1. No integrals or Stirling estimates are used.

[ZetaZeros.lean](lean/ZetaZeros.lean) proves step A2.3. Jensen's formula on the disc of radius 11/4 around 2 + iT, with the two previous bounds, gives **zero_count**: for |T| ≥ 4 the zeros with 0 ≤ Re s ≤ 1 and |Im s − T| ≤ 1 number at most A + B log(1 + |T|), counted with multiplicity. Summing these counts over unit heights proves **mass**, the summability input A2. With A1 and A2 proved, **contour_of_tail** builds `ContourData` for the actual zeros from the contour remainder A3 alone.

[ZetaContour.lean](lean/ZetaContour.lean) proves step A3.1. **tri_laplace** computes the two-sided Laplace transform of the triangular kernel of `primeTerm` as the weight W_h. **tri_inversion** inverts it on every vertical line by Mathlib's Fourier inversion theorem. **prime_line** expands −ζ′/ζ as the von Mangoldt series on Re s = 2 and exchanges it with the integral, so that ∫ (−ζ′/ζ)(s) W_h(s − 1/2) e^(s−1/2)t dξ = primeSum h t for s = 2 + 2πiξ.

[ZetaLogDeriv.lean](lean/ZetaLogDeriv.lean) proves step A3.2. **borel_caratheodory** derives the Borel–Carathéodory bound for a derivative from Mathlib's Schwarz lemma and Cauchy estimate. **factor_zeros** divides an analytic function by its zeros on a set, each to its full multiplicity. **landau** combines them with a primitive of g′/g on a disc and the maximum modulus principle: f′/f minus the partial fractions of the nearby zeros is O(log(M/m) + N). Applied to ζ on discs around 2 + iT, **zeta_logDeriv_left** gives ‖ζ′/ζ‖ ≤ C log(2 + |t|) on the line Re s = −1/2. **zeta_logDeriv_heights** finds, near every height |T₀| ≥ 5, a height T where ζ has no zeros for −1/2 ≤ Re s ≤ 2 and ‖ζ′/ζ‖ ≤ C log²(1 + |T₀|).

[ZetaResidue.lean](lean/ZetaResidue.lean) proves step A3.3. Mathlib has Cauchy's theorem for rectangles but no residue theorem. **rectInt_inv** computes ∮ dz/(z − a) = 2πi around a rectangle from branches of the logarithm, and **rect_residue** subtracts principal parts and applies Cauchy's theorem to the rest. (s − 1)ζ(s) and W_h are shown to be entire, and **zeta_rect** gives, for the rectangle with corners −1/2 − iT₁ and 2 + iT₂ between zero-free heights, ∮ −ζ′/ζ(s) W_h(s − 1/2) e^((s−1/2)t) ds = 2πi (W_h(1/2) e^(t/2) − Σ_ρ m_ρ W_h(ρ − 1/2) e^((ρ−1/2)t)), summed over the zeros inside with multiplicity.

[ZetaExplicit.lean](lean/ZetaExplicit.lean) proves step A3.4 and completes A3. Along zero-free heights T → ±∞ the horizontal sides vanish (**horiz_tendsto**), the line Re s = 2 gives 2π·primeSum by A3.1 (**right_line**), and the zero sums converge to `signal h zeroMult` because the zero coefficients are absolutely summable. **explicit_formula** gives, for every t, discrepancy − signal = −(2π)⁻¹ ∫ (−ζ′/ζ)(s) W_h(s − 1/2) e^((s−1/2)t) dy on s = −1/2 + iy, and **left_bound** makes that integral O(e^(−t)). So **contourData** proves `ContourData h zeroMult` for every h > 0 with no hypotheses, and **edge_subexp_iff_rh** states `Subexp h (edge h) ↔ RiemannHypothesis` outright. That equivalence does not prove RH: the edge estimate is still open, and it is equivalent to RH.

[ZetaHigher.lean](lean/ZetaHigher.lean) proves step A4, the bound of ArithmeticEnergy.md, Section 4. Chebyshev's bound θ(n) ≤ n log 4 comes from Mathlib's `primorial_le_4_pow` (**theta_le**). Grouping the prime powers p^k with k ≥ 2 by exponent (**higher_sum_le**) and using u e^(−u/6) ≤ 6 gives ‖higherPowers h t‖ ≤ (log 4/h) e^h (1 + 6/log 2) for t ≥ 0 (**higher_bound**), so **higher_controlled** proves `Controlled h (higherPowers h)`. With A3, **primeOnly_iff_rh** states `Subexp h (primeOnly h) ↔ RiemannHypothesis` with no other hypothesis. Again this is an equivalence: the estimate for the sum over primes is open.

[ZetaFinal.lean](lean/ZetaFinal.lean) is the A5 assembly. **rh_of_edge** and **rh_of_primeOnly** derive `RiemannHypothesis` from one subexponential estimate at one positive width, with no other hypothesis. **edge_exists_iff_rh** and **primeOnly_exists_iff_rh** show that each premise is itself equivalent to RH. **RH is not proved here**: supplying either premise unconditionally is the open problem.

[Proof checklist](documents/LEAN_CHECKLIST.md) tracks completed results, conditional theorems, open analytic assumptions and the next contraction estimate. Its declaration index links to the Lean sources.

## What would prove the Riemann Hypothesis?

**rh_iff_coverage** proves an equivalence with mathlib’s RiemannHypothesis. Every nontrivial zero in that definition would have to equal the point 1/2 at height zero or a point 1/2 ± iΓ(a) with 0 < a < π. Both signs are included. The zero-height case keeps the equivalence independent of any separate evaluation at 1/2.

This coverage statement remains unproved. For a hypothetical off-line zero σ + it with t > 0, inversion still gives Γ(a) = t. Evaluating ζ at 1/2 + iΓ(a) changes the real part and cannot establish σ = 1/2.

## Verification

On this computer run the following from C:\unfolding in PowerShell.

    .\ZetaLean\check.cmd

The script uses the workspace toolchain in tmp\leancheck when present. With a fresh copy, install Lean through elan and run these commands in the project directory with network access for the dependencies.

    lake exe cache get Mathlib.NumberTheory.LSeries.RiemannZeta Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.GCongr Mathlib.Analysis.Calculus.ParametricIntervalIntegral Mathlib.Analysis.Complex.LocallyUniformLimit
    lake exe cache get Mathlib.Analysis.Fourier.AddCircle Mathlib.Analysis.InnerProductSpace.PiL2
    lake exe cache get Mathlib.NumberTheory.LSeries.Nonvanishing Mathlib.Analysis.Analytic.Order Mathlib.Analysis.NormedSpace.Connected Mathlib.NumberTheory.ZetaValues Mathlib.Analysis.Real.Pi.Bounds
    lake exe cache get Mathlib.Analysis.Calculus.MeanValue Mathlib.Analysis.SpecialFunctions.Pow.Deriv Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Analysis.Complex.RealDeriv Mathlib.Analysis.Complex.Convex Mathlib.Analysis.PSeries Mathlib.Analysis.Complex.JensenFormula
    lake exe cache get Mathlib.Analysis.Fourier.Inversion Mathlib.Analysis.SpecialFunctions.ImproperIntegrals Mathlib.NumberTheory.LSeries.Dirichlet
    lake exe cache get Mathlib.Analysis.Complex.Schwarz Mathlib.Analysis.Complex.HasPrimitives Mathlib.Analysis.Calculus.LogDeriv
    lake exe cache get Mathlib.Analysis.Complex.CauchyIntegral Mathlib.Analysis.Complex.RemovableSingularity
    lake exe cache get Mathlib.Analysis.SpecialFunctions.JapaneseBracket Mathlib.MeasureTheory.Integral.IntegralEqImproper
    lake exe cache get Mathlib.NumberTheory.Primorial Mathlib.Data.Nat.Factorization.PrimePow
    lake build PrimeScale PowerPairs GammaCells
    lake env lean lean/PrimeLoss.lean
    lake env lean lean/GammaMismatch.lean
    lake env lean lean/AnalyticInputs.lean
    lake env lean lean/ZetaGrowth.lean
    lake env lean -o .lake/build/lib/lean/ZetaZeros.olean ZetaZeros.lean
    lake env lean -o .lake/build/lib/lean/ZetaContour.olean ZetaContour.lean
    lake env lean -o .lake/build/lib/lean/ZetaLogDeriv.olean ZetaLogDeriv.lean
    lake env lean -o .lake/build/lib/lean/ZetaResidue.olean ZetaResidue.lean
    lake env lean -o .lake/build/lib/lean/ZetaExplicit.olean ZetaExplicit.lean
    lake env lean -o .lake/build/lib/lean/ZetaHigher.olean ZetaHigher.lean
    lake env lean lean/ZetaFinal.lean

Lean and mathlib are pinned to v4.24.0. The twenty-seven files print 473 original, 7 energy, 8 arithmetic growth, 10 prime refinement, 15 cross-term, 8 joint, 13 correlation, 13 single-function, 14 scale, 13 loss, 12 shift, 9 calibration, 24 cycle, 76 fold, 42 signed-error, 24 full prime-power, 14 signed pair, 12 joint mismatch, 6 analytic-input, 5 growth, 6 zero-count, 4 contour, 8 log-derivative, 6 residue, 9 explicit-formula, 6 higher-power and 4 final axiom reports. Each should list only propext, Classical.choice and Quot.sound.

## Local sources

- ../output/pdf/Unfolding_and_Torus_Geometry.pdf
- ../scripts/theorem11_lattice_map.py

The Python command below, run from the parent folder, reproduced the first detected bracket [14.125, 14.25] with t ≈ 14.134725141735 and a ≈ 0.589696164586. This is a numerical illustration.

    python scripts/theorem11_lattice_map.py scan --first

## Section 17 extension — pages 32–37

Theorem **midpoint_lock** proves (17.36) has exactly the midpoint root on 0 < x < 1 for 0 < a ≤ π/2. The proof expands cos(ax + a(1−x)) ≥ 0 to obtain AB ≥ 1, then eliminates the second factor. **lock_range** proves that |γ| ≥ 2 puts the principal parameter in this interval.

For s = x + iγ in the open strip with |γ| ≥ 2, **balance_to_lock_iff** identifies the precise logical gap. The statement that vanishing of both eta components forces Φ(principal(|γ|), x) = 0 is equivalent to saying that if ζ(s) = 0 then x = 1/2. Neither implication inside this equivalence is assumed or proved unconditionally. Heights below 2 are outside this result.

Equation (17.30) preserves the zero set under reflection. It does not force each individual zero to be fixed. Equation (17.38) also shows why sampling alone is insufficient when a nonzero odd harmonic vanishes at every node.

---

Yes. Section 17 provides a stronger mathematical route through **Theorem 10 midpoint locking and Theorem 11 height assignment**. I have extended the Lean proof using these results.

## 1. Horizontal locking — Section 17.13, page 34

From equation (17.36), define

\[
A=\cot(ax),\qquad B=\cot(a(1-x)),\qquad S=\sqrt{AB}.
\]

Your kernel factors as

\[
\Phi(a,x)=(S-A)(S+A-1).
\]

For \(0<a\leq\pi/2\) and \(0<x<1\),

\[
AB=1+\cot(a)(A+B)\geq1.
\]

Consequently, \(S+A-1>0\). Therefore,

\[
\begin{aligned}
\Phi(a,x)=0
&\iff S=A\\
&\iff AB=A^2\\
&\iff A=B\\
&\iff ax=a(1-x)\\
&\iff \boxed{x=\frac12}.
\end{aligned}
\]

**Lean verified this entire midpoint-locking result.**

## 2. Vertical assignment — Section 17.8, page 25

Your height equation is

\[
\Gamma(a)=\cot(a/2)\bigl(\cot(a/2)+1\bigr).
\]

Since

\[
\Gamma(\pi/2)=2,
\]

and \(\Gamma\) is strictly decreasing,

\[
\gamma\geq2
\implies
0<a(\gamma)\leq\frac{\pi}{2}.
\]

Thus every height \(\gamma\geq2\) has a unique principal parameter within the proven midpoint-locking range.

**Lean verified this result too.**

## 3. Connecting both results to the Riemann Hypothesis

Section 17.6 establishes the balance criterion

\[
\zeta(x+i\gamma)=0
\iff C(x,\gamma)=D(x,\gamma)=0.
\]

Combining the results gives the following proof structure.

\[
\boxed{\zeta(x+i\gamma)=0}
\]

\[
\Downarrow\quad\text{Section 17.6}
\]

\[
\boxed{C(x,\gamma)=D(x,\gamma)=0}
\]

\[
\Downarrow\quad\color{red}{\text{Remaining implication}}
\]

\[
\boxed{\Phi(a(\gamma),x)=0}
\]

\[
\Downarrow\quad\text{Section 17.13}
\]

\[
\boxed{\operatorname{Re}(s)=\frac12}
\]

The remaining mathematical question is therefore very specific:

\[
\boxed{
C(x,\gamma)=D(x,\gamma)=0
\implies
\Phi(a(\gamma),x)=0
}
\]

Section 17.11 establishes reflection symmetry, but an off-line pair could also satisfy that symmetry. Section 17.14 additionally demonstrates how a nonzero odd harmonic can vanish at every sampled lattice point.

Those observations explain why the remaining implication requires an independent argument.

## 4. Updated Lean verification

| Mathematical result | Status |
|---|---|
| Theorem 10 midpoint locking | ✅ Verified |
| Theorem 11 height inversion | ✅ Verified |
| Height range \(\gamma\geq2\) | ✅ Verified |
| Zeta balance equivalence using the product | ✅ Verified |
| Equivalence of the remaining implication to the critical-line conclusion in this range | ✅ Verified |
| Universal balance-to-lock implication | Open |

### Updated files

- [Lean proof with Section 17 extension](lean/ZetaLean.lean)
- [Updated mathematical explanation](README.md)
- [Complete Lean project ZIP](https://github.com/shaimaasultan/Unfolding-and-torus-geometry/blob/main/unfolding/ZetaLean-source.zip)
- [Original PDF](https://github.com/shaimaasultan/Unfolding-and-torus-geometry/blob/main/unfolding/pdf/Unfolding_and_Torus_Geometry.pdf)

All four principal Lean theorem checks passed without `sorry` placeholders.

**The most important next mathematical target is connecting equation (17.16) directly to equation (17.36).** That would establish the critical-line conclusion for the covered heights. Heights below 2 would also require treatment for a complete proof.

## Theta integral and horizontal derivative

[Read the bounded-height argument](documents/ThetaWell.md) and [numerical comparisons](theta_check.csv). The new Lean theorems verify the kernel sign, conditional implication, and scalar estimates. The integral derivation is given in the note. Global positivity remains open. Rechecking the extended source prints eight axiom reports. For a fresh mathlib cache include Mathlib.Analysis.Calculus.LocalExtr.Basic and Mathlib.Tactic.LinearCombination in the cache command above.

## Section 17.14 and the JMR paper

[Integral, midpoint, height and review of Theorems 1–17](documents/IntegralLink.md). The half-coordinate integral with frequency 2a gives sin(ax). Its reflection gives a unique midpoint, while the cosine-to-integral ratio recovers the height. The model also separates cancellation from vanishing on the lattice. The latest source prints 13 axiom reports. Include Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus in a fresh cache download.

## Dividing the torus coordinate by sine

[Derivation, midpoint and compatibility test](documents/TorusSine.md). Taking the logarithm of the relative radius gives the odd harmonic for the chosen angle. If the same centered remainder has even part 1, Theorem 14 H3 forces a linear odd part instead. The extended Lean source now prints 21 axiom reports.

## Even returns

[Even cycles at nkπ](documents/EvenCycles.md) explains the normalized value 1 at full meridian returns, the integral at half and full turns, and the distinction from a constant even function. The [centered scaling proof](documents/EvenCycles.md#scaling-the-centered-lattice) maps the original lattice onto the cycle lattice. It proves how the harmonic integral and joint zeta test transform, and when the fixed-frequency samples return.

## Theorem 5 on the scaled cycle lattice

[Proof and contour checks](documents/Theorem5Cycles.md). At every full meridian return, the reflected difference of the displayed series and finite trigonometric terms vanishes. The remainder has exactly the reflected difference of its tail. The note explains the convergence issue in (4.7) and the distinction between the two kernels. The extended proof prints 36 axiom reports.

## Symmetric k-sum pairs and exponential cancellation

[Comparison with the two MATH_e papers](documents/PairingCheck.md). Includes the reflected amplitude ratio, a weighted identity, the compatibility condition for the two printed equations, and a binary64 check. The current Lean source prints 40 axiom reports.

## Half-angle and Theorem 5 coefficients

[Half-angle derivation and cycle test](documents/HalfAngle.md). The first half-turn determines the coefficient condition invisible at full turns. The updated source prints 45 axiom reports.

## Unique balanced ratio and the completed zeta function

[Normalized balance and endpoint checks](documents/NormalizedBalance.md). The project verifies the unit coefficient pair, angular residue, Theorem 5 coefficient ambiguity, regularity of the completed logarithmic derivative at both endpoints, and the obstruction in (4.6). The current Lean source prints 55 axiom reports.

## Endpoint residues and Euler reflection

[Calculation, corrected image identity and projection](documents/EndpointResidues.md) and [numerical check](script/check_residues.py). The bare kernel residues are opposite. Multiplication by the completed logarithmic derivative gives equal weights before the exponential. The unique normalized pair follows after rescaling the argument and projecting the real mode onto its midpoint-even part. The raw residue sum does not force that projection. The latest source prints 62 axiom reports. Include Mathlib.Analysis.SpecialFunctions.Gamma.Beta in a fresh cache download.

## Odd cancellation in the complete remainder

[Conditional proof, required tail samples and counterexample](documents/CompleteCancellation.md). Lean checks the exact cancellation criterion, the limitation of scaled sampling, and the consequence of imposing the same global harmonic model, H3 and origin symmetry together. See joint_rigidity and zero_sum_test. These assumptions have not been proved for the actual contour. The current source prints 71 axiom reports.

## Five-step roadmap and dense lattice proof

[Refined grids, integral projection and H3](documents/RefinedLattice.md). For a fixed continuous odd projection, cancellation on all positive integer refinements is equivalent to vanishing everywhere. Integer cycles alone do not imply refinement cancellation. With H3 applied to the same continuous remainder, all refinements force its midpoint value to vanish. The normalized harmonic component and the total remainder must be distinguished. The latest source prints 83 axiom reports.

## First refinement in every harmonic cycle

[Quarter-turns and the original height](documents/QuarterCycles.md). For fixed a the first m = 2 point of each cycle has a cotangent offset π/4 modulo π. One factor determines the height. The full product is −1 away from its exceptional parameter. The latest source prints 89 axiom reports.
## Complete remainder at the first refinement

[Quarter-turn cancellation and the surviving harmonics](documents/QuarterCancellation.md) derives the exact tail identity at m = 2. Under a single odd frequency, equality of the reflected zero sums at one quarter-turn suffices for global odd cancellation if the local kernel decomposition holds. Two counterexamples show what the grid and kernel alone leave undetermined. The analytic identity for the zeta remainder remains open. The current Lean check prints 97 axiom reports.

## Figure 1 and the functional equation

[Functional equation and scaled cotangent kernel](documents/FunctionalKernel.md) explains the final division on p. 12, the two scaled arguments at the first refinement, and the RH-independent identity variable_pair_fe. This stage brought the total to 103 axiom reports.

## Odd derivative on the 2a-lattice

[Centered phase, derivative and explicit formula](documents/PhaseDerivative.md) tests a spectral weight built from the derivative of the normalized spatial kernel. The weight has the reflection symmetry of Lemma 16. With vanishing endpoints, it multiplies each mode by its centered frequency. Equations (5.6) and (5.7) require additional identification and interpolation arguments. A [numerical example](script/check_phase.py) uses a smooth interior profile and three regular spectral inputs. This stage brought the total to 113 axiom reports.

## Testing the complete remainder with the derivative weight

[Contour reflection, paired zeros and cancellation](documents/XiCancellation.md) tests the exponential in (5.1) and (5.3) with the completed xi function. The earlier conditional cancellation proofs still pass. The new interpolation theorem forces every coefficient to vanish if the full complex reflection, interpolation and summation assumptions hold. Cancellation with nonzero spectral data remains open. See the [numerical check](script/check_zero_pairs.py). This stage brought the total to 121 axiom reports.

## Collective cancellation at fixed a

[Phase constraints on symmetric spectral cutoffs](documents/CollectiveCancellation.md) separates complex cancellation from the real first-refinement test. The proofs cover finite sums and their pointwise limits when they exist. The [fixed-scale experiment](script/check_collective.py) tests up to 20 pairs. Establishing convergence and cancellation for the actual remainder remains open. This stage brought the total to 130 axiom reports.

## Decay and half-angle balance

[Normalization and decay](documents/NormalizationDecay.md) compares two finite windows with a whole-line Gaussian extension. The latter provides absolute convergence but fails balance for the tested positive family. The [numerical experiment](script/check_normalization.py) also checks a signed combination fitted to one refinement. The document distinguishes the written tail argument from the formalized sign and calibration lemmas. This stage brought the total to 140 axiom reports.

## Signed normalization across successive refinements

[Signed cell normalization](documents/SignedCells.md) derives a zero-independent family with exact spatial cell balance at any chosen finite set of levels. The [spectral experiment](script/check_signed_cells.py) tests the Gaussian and modulated versions. Spatial compatibility does not ensure spectral compatibility. This stage brought the total to 152 axiom reports.

## Spatial and spectral determinant transfer

[Transfer identity and counterexample](documents/DeterminantTransfer.md) explains why the signed Gaussian at levels 4 and 5 has zero spatial determinant and negative spectral determinant in the whole-line model. Lean verifies the transfer algebra, finite pair expansion, sign criterion and perturbation bound. The infinite-spectrum sign proof is written separately. The [numerical check](script/check_transfer.py) compares three ways of computing the determinant. This stage brought the total to 161 axiom reports.

## Interior weighted moments

[Finite-window analysis](documents/InteriorMoments.md) constructs a signed normalization giving Pf = Re at every finite cutoff, independently of the heights. The coefficient that cancels the spectral columns removes the derivative signal and differs from the spatial coefficient. The note includes a separate written proof of nonconvergence for the raw cutoffs of this example. The [numerical check](script/check_interior.py) compares two profiles. This stage brought the total to 175 axiom reports.

## Phase reconciliation on the 2a-lattice

[Relative quarter-turn and spectral information](documents/PhaseReconciliation.md) shows how a shift at level 2L rewrites the matched sum as a calibrated difference. It preserves the original spectral response. The cancelled difference alone carries no signal. The note includes a written classification of compatible relative shifts and a [numerical check](script/check_quarter_turn.py). This stage brought the total to 186 axiom reports.

## Integer pi resonance and height selection

[Integer cycles and the half-angle map](documents/IntegerPiCycles.md) derives $W_L(a)=-in\pi$ when $La=n\pi$, including the exact $-10\pi i$ example. Lean proves that the recovered angles approximate any principal angle and that the resulting zeta values converge to zero exactly at critical-line zero heights. That search uses a Hardy Z test. The heat test below replaces it with a real cycle integral. The [grid search](script/check_integer_cycles.py) produced [14 numerical candidates](cycle_candidates.csv) between heights 10 and 65 without a list of known zeros. This stage brought the total to 200 axiom reports.

## Successive refinements and heat-weighted cycles

[The level-one test](documents/HeatCycles.md) uses a normalized second derivative on each integer mode and a Mellin integral. Lean proves that successive score differences vanish for every interior angle. The scores themselves converge to one exactly when $1/2+i\Gamma(a)$ is a zero. The heat rule and Mellin weighting are additional inputs. The [search](script/check_heat_cycles.py) found [14 candidates](heat_candidates.csv) between heights 10 and 65 without calling zeta or importing zero heights. This stage brought the total to 210 axiom reports.

## Uniqueness of the heat and Mellin rules

[Refinement, composition and reciprocal symmetry](documents/RefinementUniqueness.md) explains two conditional uniqueness proofs and two counterexamples. The mode rates are forced to be $\pi k^2$ under positive continuous time composition, first-mode damping, quadratic refinement and reciprocal trace symmetry. Normalized spectral composition, a real derivative at zero and pointwise reflection give the Mellin factor $x^{s/2}$ relative to $dx/x$. Integer refinement and reciprocity alone allow other choices. This stage brought the total to 231 axiom reports.

## Successive cycle compatibility from level two

[Successive levels and the combined refinement](documents/SuccessiveCompatibility.md) distinguishes the automatic identity $B_m B_n=B_{mn}$ from agreement of the totals at consecutive levels. The latter, starting at level two with the stated regularity, implies both composition laws. Matching the centered difference on the squared phase fixes the clock multiplier $m^2$. The note identifies the extra weighted cancellation and mode assumptions required to recover the heat and Mellin rules. This stage brought the total to 251 axiom reports.

## Weighted test at levels 2, 3 and 6

[The half-angle example](documents/SixCellTest.md) uses the signed normalization with $a=\pi/2$, $G=1$ and $L=6$. All three spatial cells cancel. The cosine-weighted integrals are strictly negative and the level-3 row has a nonzero transfer defect for the normalized derivative transform. Pointwise phase composition survives. Two direct frequency substitutions fail quadratic time scaling. See the [numerical check](script/check_six_cells.py). This stage brought the total to 276 axiom reports.

## Composing phases before integration

[Pointwise phase composition](documents/InsidePhase.md) preserves the three harmonic responses and cancels a balanced pair of cell masses multiplied by the same full-window signal. The actual phase-weighted cell integral stays nonzero at frequency 6. Differentiating the phased primitive instead gives a correction that cancels for every frequency. The phase curvature has quadratic frequency scaling and recovers the heat sum under the earlier heat rule. See the [quadrature check](script/check_inside_phase.py). This stage brought the total to 296 axiom reports.

## Completion factor and the correction term

[The logarithmic derivative calculation](documents/CompletionCorrection.md) isolates the polynomial factor in $\xi=P\Lambda$. The scaled difference of the two logarithmic derivatives extends to $(s-1/2)/2$ everywhere. The scaled xi term alone leaves an explicit residual. The note distinguishes the paper's Fourier frequency from the centered transform and gives the remaining test for (5.6). See the [numerical cross-check](script/check_completion_correction.py). This stage brought the total to 318 axiom reports.

## Residues of the remaining completion term

[The residue alignment criterion](documents/ResidueLock.md) treats nonreal zeros of any multiplicity for the signed level-six kernel. With the local equation (5.6) hypothesis, the two residues $\alpha,\beta$ satisfy $\operatorname{Im}(\alpha\overline\beta)=0$ exactly when the zero lies on the critical line. Reciprocal phase symmetry permits a nonzero value. The proof also covers the candidate numerator defined by the product itself. Proving alignment for the actual zeros remains open. See the [numerical check](script/check_residue_lock.py). This stage brought the total to 346 axiom reports.

## Lemma 19 and the measured height

[The independent transform calculation](documents/IndependentNormalization.md) distinguishes the ordinary limit in (5.6) from the first-order limit at a pole of $\xi'/\xi$. For a continuous compact-window input, the quotient tends to zero. Its first-order coefficient retains $\widehat A_a(\rho)/m$ at multiplicity $m$. For a nonzero isolated mode, two limiting magnitudes recover $\Im\rho$ without knowing its amplitude. The [numerical check](script/check_independent.py) tests both approach directions. Common scaling cannot force alignment of two surviving residues. This stage brought the total to 363 axiom reports.

## Phase measurement under successive refinements

[The phase calculation](documents/IndependentNormalization.md#5-measuring-the-real-part-under-successive-refinements) measures the real part using the same isolated nonzero mode. The centered imaginary product vanishes at a positive separation up to one exactly on the critical line. Its slope at zero is $|M_\rho(0)|^2(\Re\rho-1/2)$. Reciprocal phase composition alone permits nonzero slopes. The [numerical check](script/check_independent.py) compares successive subdivisions with the combined refinement. This stage brought the total to 371 axiom reports.

## Scaled limit on the 2a-lattice

[The scaled limit](documents/IndependentNormalization.md#6-the-scaled-limit-on-the-2a-lattice) is $|b|^2(\Re\rho-1/2)/(2a)$ for an isolated mode. An optional second real spatial weighting contributes its squared midpoint value. That extra weighting can cause finite sign changes. Even when the common amplitude varies with refinement, convergence to zero off the line requires loss of amplitude. The [numerical test](script/check_independent.py) checks the sign changes. This stage brought the total to 381 axiom reports.

## Single normalization in equation (5.6)

[The paper comparison](documents/IndependentNormalization.md#7-where-the-normalization-enters) separates the spatial product in (5.2) from the spectral quotient in (5.6). With the calibrated product as Fourier input, the first-order coefficient $b=\widehat A_a(\rho)/m$ already includes normalization. The recovered mode gives $|b|^2(\Re\rho-1/2)/\pi$ at $a=\pi/2$. A denominator of $4\pi$ describes a second weighting of the samples. The [numerical check](script/check_independent.py) compares both with the same input. This stage brought the total to 389 axiom reports.

## Translated lattice and simultaneous offsets

[Translation and the offset average](documents/IndependentNormalization.md#8-translated-lattice-and-simultaneous-offsets) give the exact local limit $(\Re\rho-1/2)/(2a)$ for a nonzero isolated mode. At every subdivision, all locally normalized forward measurements agree, even when the common limit is nonzero. The [numerical check](script/check_independent.py) tests moving bases and reflections. This stage brought the total to 406 axiom reports.

## Offset averages and the complete remainder

[The complete remainder calculation](documents/RemainderOffsets.md) separates the interactions of $T_a,P_a,R_a$ with the zero sum using a common denominator. For a real nonvanishing total signal and a nonvanishing zero sum, the correction must tend to $-1/(4a)$ for the zero sum's local average to vanish. A separate energy-weighted calculation handles zeros in the signed spatial example. The [numerical checks](script/check_remainder_offsets.py) use model signals. The actual zeta coefficients and individual cancellation remain open. This stage brought the total to 426 axiom reports.

## Theorem 5 parity and reflected cells

[The parity calculation](documents/RemainderOffsets.md#7-theorem-5-and-the-sign-of-the-combined-correction) proves that the combined correction has opposite limits on reflected regular cells and a zero limit on a centered regular cell. Parity and lattice calibration alone do not force $-1/(4a)$. The [model checks](script/check_remainder_offsets.py) distinguish this result from an assertion about actual zeta coefficients. This stage brought the total to 442 axiom reports.

## Gamma calibration and the minus pi term

[The cycle and phase comparison](documents/RemainderOffsets.md#8-gamma-calibration-integer-cycles-and-the-minus-pi-term) proves the signed midpoint match at $a=\pi/2$, $L=2$ and the normalized cycle value $-1/(4a)$. The proposed equality of magnitudes fails at every nonreal point on the critical line. A smooth family with fixed calibration and parity realizes arbitrary first-cell corrections. The [numerical checks](script/check_remainder_offsets.py) compare these quantities. This stage brought the total to 459 axiom reports.

## Full-window integer cycles

[Counting periods over the full window](documents/IntegerPiCycles.md#full-window-cycles) gives $L(2a)=n\pi$ and $W_L=-in\pi/2$. The earlier grid is the even subsequence. With the extra frequency condition $\Gamma(a)=2L$, the first cycle uniquely selects $a=\pi/2,L=1$ on $0<a<\pi$. The [numerical checks](script/check_full_window.py) compare candidate heights with zeta. The relative phase and zero selection remain open. This stage brings the total to 473 axiom reports.

## Three-scale signed prime-error cancellation

[Detailed mathematical analysis](documents/PrimeError.md#exact-composition-before-integration) shows how the two refinement steps from $d$ to $4d$ combine four consecutive residuals. The [Lean proof](lean/PrimeError.lean) establishes exact interior cancellation for the reciprocal weights and identifies the correction that remains in the original average. The [numerical check](script/check_prime_error.py) compares both scales across ten parent cells.

## Reciprocal endpoint obstruction and projected contraction

[Detailed mathematical analysis](documents/PrimeError.md#reciprocal-endpoints-and-the-obstruction-from-prime-squares) explains why the prime-square contribution prevents the raw endpoint gap from vanishing. The [Lean proof](lean/PrimeError.lean) gives a sufficient condition for contraction after projection onto modes $0,\pm1$. All ten cells passed the [numerical check](script/check_prime_endpoint.py). Whether the condition holds for every sufficiently large cell remains open.

## Complete prime powers and projected contraction

[Detailed mathematical analysis](documents/FullPowers.md) tracks the restored von Mangoldt weights through both refinement steps. The [Lean proof](lean/FullPowers.lean) gives the projected criterion and the [numerical check](script/check_full_powers.py) compares the folded coefficients with direct integration. Eventual contraction remains open.

## Signed correlations between prime powers

[Detailed mathematical analysis](documents/PowerPairs.md) separates the diagonal, powers of one prime and pairs with different prime bases. The [Lean proof](lean/PowerPairs.lean) identifies the exact lower bound for P1-F. The [numerical check](script/check_power_pairs.py) tests ten cells. The eventual bound remains open.

## Reciprocal folding and distinct-prime correlations

[Detailed mathematical analysis](documents/OuterFold.md) derives relative alignment of the inner and outer parent contributions and shows why the fold alone leaves the sign open. The [numerical check](script/check_outer_fold.py) measures sensitivity at the reference width.

## Gamma calibration and joint mismatch

[Detailed mathematical analysis](documents/GammaMismatch.md) explains why a common phase preserves both costs and derives a sufficient Gram determinant bound. The [Lean proof](lean/GammaMismatch.lean) connects the joint test to P1-F. The [numerical check](script/check_gamma_mismatch.py) covers four calibrations. The eventual arithmetic bound remains open.
