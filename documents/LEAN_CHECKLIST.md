# Lean proof checklist

[Project README](../README.md) · [Open proof obligations](#open-proof-obligations) · [Completed stages](#completed-stages) · [Verification](#verification) · [Declaration index](#declaration-index)

**Status on 16 December 2026 — RH remains open.** The project has proved several reductions to arithmetic bounds. The missing step is an unconditional estimate for the actual arithmetic signal, together with the analytic inputs needed to apply the chosen reduction.

A checked box records the statement described beside it. **Conditional** means Lean proves an implication or equivalence with explicit hypotheses. The hypotheses may still be open. **Written** and **numerical** results are tracked separately. Unchecked boxes describe work still to do. The different routes are alternatives.

## Open proof obligations

### Next comparison to settle

- [ ] **P1-F. Full prime powers.** For a fixed calibrated $d>0$, prove the eventual inequality in [FullPowers.exact_test](../lean/FullPowers.lean) for the actual von Mangoldt distribution. The sufficient test is $2(P(X)+P(Y))\le B_n$ with the full-power vectors and budget in [the analysis](FullPowers.md). Here $P$ sums squared magnitudes at $0,\pm1$. Establish the bound beyond a threshold for all parent indices or exhibit a sequence of actual violations. The ten checks are finite evidence.
- [ ] **P1-F signed correlations.** Prove $C_n\ge -D_n-S_n$ eventually for distinct prime bases. A sufficient target is $C_n+M_n\ge\delta>0$ eventually with the [linear main term](PowerPairs.md). Keep P1-F open until the arithmetic inequality is proved.
- [ ] Formalize the written diagonal and shared-base estimates to supply the two limit hypotheses of `centered_suffices`.
- [ ] **P1-F joint bound.** Prove $R+E\le B_n$ eventually for the actual weights. One sufficient estimate is $2G\le(B_n-R)p$ when $p>0$ and $h\le0$. [Gram determinant test](GammaMismatch.md)
- [ ] Formalize the eventual nonvanishing and opposite alignment at the reference width. [Written relative alignment and support obstruction](OuterFold.md)
- [ ] **P2-F. From three modes to full energy.** Control the omitted frequencies and the change of cell and kernel widths. Derive `Subexp d (FullPowers.edge d)`, or prove that estimate directly. A contraction as the kernel widens does not by itself bound the finer scale.
- [ ] **P3-F. Formalize the remaining pole argument.** Supply `riemannZeta (1/2) ≠ 0` to `full_log_regular` and formalize the Euler product differentiation and identification of the continued transform. This checks removal of a specific pole, not contraction.
- [ ] **P4-F. Complete the all-power implication.** A1–A3 are proved, so [`edge_subexp_iff_rh`](../lean/ZetaExplicit.lean#L514) states `Subexp h (edge h) ↔ RiemannHypothesis` with no other hypothesis. What remains is the subexponential edge estimate itself, which is equivalent to RH. A4 is unnecessary on this route.

### Alternative prime-only route

- [ ] **P1. Bound the projected endpoint and interior terms together.** Fix a calibrated width $d=1/(4a)$, $0<a<\pi$. Use the actual prime sums and keep the signs through both refinement steps. In [PrimeError.lean](../lean/PrimeError.lean), let $X$ and $Y$ be the two vectors from `gap_projected`. Write $P(Z)=\sum_{k=-1}^{1}|Z_k|^2$ and let $B_n$ be `fourBudget d n`. Prove there is an $N$ such that for every $n\ge N$,

$$
P(X)+P(Y)+2\operatorname{Re}\sum_{k=-1}^{1}X_k\overline{Y_k}\le B_n.
$$

  The stronger condition $2(P(X)+P(Y))\le B_n$ is sufficient by `projected_gap_suffices`. If that stronger bound fails, retain the exact cross term. A proof of the weak inequality gives nonincrease. A uniform contraction factor would require a fixed factor strictly below one. [Detailed analysis](PrimeError.md) · [Numerical check](../script/check_prime_endpoint.py)

- [ ] **P2. Control omitted frequencies.** Bound the energy outside $0,\pm1$ on the same cells. If using `finite_reduction`, prove its `JumpComparison` hypotheses and control the whole finite band through $2M$ and its remainder, with a choice of $M$ valid for large cells. [Cycle estimates](PrimeCycles.md)
- [ ] **P3. Connect the quantities.** Prove a comparison from the two-step residual at widths $d,2d,4d$ to the fixed-width outgoing energy in `fresh` or `vTest`. Account for the four fine cells, offsets, frequency rescaling and the shifted support. The three-mode parent comparison alone gives no such implication. [Signed residual](PrimeError.md) · [Successive cells](GammaCells.md)
- [ ] **P4. Close one arithmetic route.** For example, prove `GammaDrift t` at a fixed $t>0$ with $d=\mathrm{gammaWidth}(t)$ and $A_n=\mathrm{cellA}(d,n)$. Find one $\delta>0$ and $N$ such that for every $n\ge N$,

$$
\mathrm{fresh}(d,n+1)+\delta\le 8\bigl(A_{n+1}-e^{-d}A_n\bigr).
$$

  This uses a different budget from P1. Lean already proves `gamma_drift_suffices` and `gamma_drift_implies_rh`. A direct proof of `vTest d` or `Subexp d (outgoing d)` could bypass P1–P4. [Gamma cells](../lean/GammaCells.lean) · [Single-function route](PrimeSingle.md)

### Analytic inputs for the arithmetic route

These items can proceed independently of P1–P4. See [ArithmeticEnergy.md](ArithmeticEnergy.md) and the structure `ContourData` in [ArithmeticGrowth.lean](../lean/ArithmeticGrowth.lean).

- [x] **A1. Actual zeros and multiplicities.** [AnalyticInputs.lean](../lean/AnalyticInputs.lean) proves `strip : Strip` from the functional equation and Mathlib's nonvanishing on $\Re s\ge1$. It defines `zeroMult` as the actual order of vanishing, proves `zeroMult_pos` and the local factorization `zeroMult_spec`. `contour_of_inputs` builds `ContourData h zeroMult` from A2 and A3 alone. The width is positive by `gamma_width_pos`.
- [x] **A2. Summability.** Prove `Mass center zeroMult`, the convergence of $\sum_\rho m_\rho/\max(1,|\rho-1/2|)^2$, from a zero-count estimate.
  Mathlib v4.24 has Jensen's formula (`MeromorphicOn.circleAverage_log_norm`) and Phragmén–Lindelöf, but no growth bound for ζ in the strip and no zero count. Planned steps:
  - [x] **A2.1** Lower bound on $\Re s\ge2$: $|\zeta(s)|\ge 2-\pi^2/6>0$ from the Dirichlet series. [`zeta_lower_bound`](../lean/AnalyticInputs.lean#L139) · [`zeta_lower_pos`](../lean/AnalyticInputs.lean#L171)
  - [x] **A2.2** Polynomial growth: $|\zeta(\sigma+it)|\le C_\delta(1+|t|)^2$ for $-1+\delta\le\sigma\le5$, $|t|\ge1$. [ZetaGrowth.lean](../lean/ZetaGrowth.lean) sums closed-form trapezoid errors for $x^{-s}$, continues ζ to $\Re s>-1$ off the real axis by the identity theorem and avoids Stirling. [`zeta_growth`](../lean/ZetaGrowth.lean#L339) · [`zeta_growth_strip`](../lean/ZetaGrowth.lean#L401) ($\sigma\ge-3/4$). The line $\Re s=-1$ is not reached, so A3.2 uses the line $\Re s=-1/2$.
  - [x] **A2.3** Local zero count: Jensen on the disc of radius $11/4$ centred at $2+iT$ gives at most $A+B\log(1+|T|)$ zeros, with multiplicity, in $0\le\Re s\le1$, $|\Im s-T|\le1$ for $|T|\ge4$. [`jensen_count`](../lean/ZetaZeros.lean#L33) · [`zero_count`](../lean/ZetaZeros.lean#L115)
  - [x] **A2.4** Sum over unit heights: zeros with $|\Im\rho|<4$ have bounded total multiplicity because the divisor of ζ has finite support on a compact set that avoids a disc around the pole, and each band $k\le|\Im\rho|<k+1$, $k\ge4$, contributes at most $2(A+B\log(k+2))/k^2$. [`low_zeros_bound`](../lean/ZetaZeros.lean#L218) · [`band_bound`](../lean/ZetaZeros.lean#L266) · [`mass`](../lean/ZetaZeros.lean#L311) · [`contour_of_tail`](../lean/ZetaZeros.lean#L407)
- [x] **A3. Contour remainder.** Formalize the transform, contour shift, residues and uniform tail estimate. **Done:** `Theorem11.Explicit.contourData` proves `ContourData h zeroMult` for every $h>0$ with no hypotheses.
  Planned steps, reusing A2.2 and A2.3:
  - [x] **A3.1** Identify the kernel transform of $-\zeta'/\zeta$ on $\Re s=2$ with the prime-power sum: with $s=2+2\pi i\xi$, $\int(-\zeta'/\zeta)(s)W_h(s-1/2)e^{(s-1/2)t}\,d\xi=$ `primeSum h t`. [ZetaContour.lean](../lean/ZetaContour.lean) computes the Laplace transform of the triangle, inverts it by Fourier inversion on vertical lines and exchanges the von Mangoldt series with the integral. [`tri_laplace`](../lean/ZetaContour.lean#L124) · [`tri_inversion`](../lean/ZetaContour.lean#L243) · [`prime_line`](../lean/ZetaContour.lean#L341)
  - [x] **A3.2** Bounds for $\zeta'/\zeta$, by a Landau lemma built from Mathlib's Schwarz lemma (Borel–Carathéodory), primitives on discs and the maximum modulus principle, applied on discs of radius $11/4$ around $2+iT$ with A2.1–A2.3. The left line is $\Re s=-1/2$, inside the A2.2 region and still left of every nontrivial zero: $\|\zeta'/\zeta(-1/2+iv)\|\le C\log(2+|v|)$. Near every height $|T_0|\ge5$ there is a height $T$ with no zeros on $-1/2\le\Re s\le2$ and $\|\zeta'/\zeta\|\le C\log^2(1+|T_0|)$ there. [`borel_caratheodory`](../lean/ZetaLogDeriv.lean#L22) · [`factor_zeros`](../lean/ZetaLogDeriv.lean#L113) · [`landau`](../lean/ZetaLogDeriv.lean#L199) · [`zeta_local`](../lean/ZetaLogDeriv.lean#L433) · [`zeta_logDeriv_left`](../lean/ZetaLogDeriv.lean#L575) · [`zeta_logDeriv_heights`](../lean/ZetaLogDeriv.lean#L683)
  - [x] **A3.3** Residue theorem on the rectangle $-1/2\le\Re s\le2$, $-T_1\le\Im s\le T_2$ between zero-free heights: $\oint -\frac{\zeta'}{\zeta}(s)W_h(s-\tfrac12)e^{(s-1/2)t}ds=2\pi i\big(W_h(\tfrac12)e^{t/2}-\sum_\rho m_\rho W_h(\rho-\tfrac12)e^{(\rho-1/2)t}\big)$. Mathlib has Cauchy's theorem for rectangles; $\oint dz/(z-a)=2\pi i$ is computed from branches of $\log$, and the principal parts are subtracted using the factorization of $(s-1)\zeta(s)$. [`rectInt_inv`](../lean/ZetaResidue.lean#L60) · [`rect_residue`](../lean/ZetaResidue.lean#L214) · [`zetaE_analyticAt`](../lean/ZetaResidue.lean#L267) · [`weight_differentiable`](../lean/ZetaResidue.lean#L309) · [`zeta_rect`](../lean/ZetaResidue.lean#L380)
  - [x] **A3.4** Let $T\to\pm\infty$ along the zero-free heights of A3.2. The horizontal sides vanish, the line $\Re s=2$ gives $2\pi$ `primeSum h t` by A3.1, and the zero sums converge to `signal h zeroMult` (its coefficients are absolutely summable by A2.4). This gives the explicit formula `discrepancy h t - signal h zeroMult t` $=-\frac1{2\pi}\int(-\zeta'/\zeta)(s)W_h(s-\tfrac12)e^{(s-1/2)t}dy$ on $s=-\tfrac12+iy$. That integral is $O(e^{-t})$, and `control_left` with exponent $1$ gives the tail. [`horiz_tendsto`](../lean/ZetaExplicit.lean#L192) · [`right_line`](../lean/ZetaExplicit.lean#L301) · [`left_bound`](../lean/ZetaExplicit.lean#L286) · [`signal_continuous`](../lean/ZetaExplicit.lean#L353) · [`explicit_formula`](../lean/ZetaExplicit.lean#L395) · [`contourData`](../lean/ZetaExplicit.lean#L502) · [`edge_subexp_iff_rh`](../lean/ZetaExplicit.lean#L514)
- [x] **A4. Higher prime powers.** [ZetaHigher.lean](../lean/ZetaHigher.lean) proves `Controlled h (higherPowers h)` for every $h>0$ from Chebyshev's bound $\theta(n)\le n\log4$ (Mathlib's `primorial_le_4_pow`), as written in ArithmeticEnergy.md, Section 4. With A3, `primeOnly_iff_rh` states `Subexp h (primeOnly h) ↔ RiemannHypothesis` with no other hypothesis. [`theta_le`](../lean/ZetaHigher.lean#L21) · [`higher_sum_le`](../lean/ZetaHigher.lean#L61) · [`higher_bound`](../lean/ZetaHigher.lean#L197) · [`higher_controlled`](../lean/ZetaHigher.lean#L274) · [`primeOnly_iff_rh`](../lean/ZetaHigher.lean#L280)
- [ ] **A5. Assemble the final theorem.** Apply one proved implication using verified inputs and an unconditional arithmetic bound. Check the final theorem has type `RiemannHypothesis` with no remaining premises. Audit its axioms and run the full check script.
  - [x] **A5.1** The assembly with its one premise. [ZetaFinal.lean](../lean/ZetaFinal.lean) derives `RiemannHypothesis` from `Subexp h (edge h)` or from `Subexp h (primeOnly h)` at one width $h>0$, with no other hypothesis, and proves each premise (at some positive width) equivalent to RH. [`rh_of_edge`](../lean/ZetaFinal.lean#L15) · [`rh_of_primeOnly`](../lean/ZetaFinal.lean#L20) · [`edge_exists_iff_rh`](../lean/ZetaFinal.lean#L25) · [`primeOnly_exists_iff_rh`](../lean/ZetaFinal.lean#L31)
  - [ ] **A5.2** Prove one premise unconditionally. Each is equivalent to RH, so this step is the open problem. P1-F, P2-F and the signed-correlation items above are attempts at it.

**Dependency check.** The forward direction from `GammaDrift` to RH needs A1–A4, positive height and the drift bound. The extra diagonal growth assumptions in `gamma_drift_iff_rh` and `v_test_iff_rh` are for the converse. Proving every converse is optional.

### Other investigations and formalization gaps

- [ ] **O1. Direct coverage.** Prove the coverage statement of `rh_iff_coverage` for every nontrivial zero, including the sign and real-axis cases, or discharge the actual horizontal sign hypotheses. The height bijection alone leaves the real part undetermined. [Original proof](../lean/ZetaLean.lean) · [Theta well](ThetaWell.md)
- [ ] **O2. Complete remainder.** Derive the required harmonic coefficients, convergence and centered odd cancellation from the actual zeta remainder. Separate cancellation in a model from an identity on the true contour. [Complete cancellation](CompleteCancellation.md) · [Collective cancellation](CollectiveCancellation.md)
- [ ] **O3. Normalization and residues.** Establish the spatial-to-spectral compatibility and individual residue alignment for the independent transform in (5.6), with nonzero channels retained. [Determinant](DeterminantTransfer.md) · [Residue test](ResidueLock.md) · [Independent normalization](IndependentNormalization.md)
- [ ] **O4. Offsets and parity.** Derive the needed correction magnitude from the actual $T_a,P_a,R_a$ terms. Parity fixes the reflected sign. The offset average still needs an argument controlling the individual coefficients. [Remainder offsets](RemainderOffsets.md)
- [ ] **O5. Zero selection.** Justify any extra curvature, time, heat and Mellin rules used for selection. Prove both necessity and sufficiency for the actual zeros. Candidate lists and sign scans do not prove completeness. [Heat cycles](HeatCycles.md) · [Uniqueness](RefinementUniqueness.md)
- [ ] **O6. Numerical certification.** If relying on scanned heights, prove the series and test-function links, certify intervals and address missed or even-multiplicity zeros. [Theorem 11 notes](../README.md)
- [ ] **O7. Relative alignment.** Formalize the written prime number theorem estimate, partial summation, weighted integral and nonvanishing of the incoming leading coefficients. Instantiate `alignment_limit`. Separately establish the quantitative error rate if using `rate_suffices`. [Alignment analysis](PrimeFold.md)
- [ ] **O8. Prime-square obstruction.** Formalize the Laplace continuation and lower bound for the unprojected prime-only gap. The full-power residual and local regularity step are now separate results in FullPowers.lean. [Endpoint analysis](PrimeError.md)

## Completed stages

### Theorem 11, geometry and functional identities

Source for this section and the next two sections is [ZetaLean.lean](../lean/ZetaLean.lean). The links below give the derivations and limits of the corresponding claims.

- [x] Establish the principal half-angle bijection, stable root, periodic branches and unique parameter for each positive height. [Project overview](../README.md)
- [x] Establish the strip product test, real and imaginary balance, critical-line equivalence and conditional bracket test. Prove `rh_iff_coverage`. [Source](../lean/ZetaLean.lean)
- [x] Derive midpoint locking, horizontal sign reductions and theta moment tests. **Conditional** on the stated sign or positivity inputs. [Theta well](ThetaWell.md)
- [x] Relate the Section 17.14 integral to lattice coordinates and distinguish total cancellation from odd vanishing. [Integral link](IntegralLink.md)
- [x] Derive the torus sine quotient and normalization on its stated domain. [Torus and sine](TorusSine.md)
- [x] Establish integer half-turns, even returns and changes of scale. [Even cycles](EvenCycles.md)
- [x] Connect Theorem 5 coefficients to the scaled lattice under the series hypotheses. [Theorem 5](Theorem5Cycles.md)
- [x] Check symmetric pair cancellation and compatibility of the k-sum equations. [Pairing](PairingCheck.md)
- [x] Match the half-angle units and isolate the coefficient detected by a half-turn. [Half-angle](HalfAngle.md)
- [x] Prove the normalized balance criterion and completed-function identities. [Balance](NormalizedBalance.md)
- [x] Compute endpoint residues and distinguish the bare cotangent pair from the reflected gamma factors. [Residues](EndpointResidues.md)
- [x] Prove the conditional odd cancellation and dense-refinement implications. [Cancellation](CompleteCancellation.md) · [Refined lattice](RefinedLattice.md)
- [x] Identify $m=2$ and the $\pi/4$ bisection in each harmonic cycle. Check the remaining conditions for the complete remainder. [Quarter cycles](QuarterCycles.md) · [Quarter cancellation](QuarterCancellation.md)
- [x] Derive the complementary kernel identities on their valid domain using the functional equation. [Functional kernel](FunctionalKernel.md)

### Spatial normalization, spectral transfer and cycle selection

- [x] Separate the spatial $2a$-lattice from its spectral transform. Calculate the derivative weight and reflected exponential. [Phase derivative](PhaseDerivative.md) · [Xi cancellation](XiCancellation.md)
- [x] Establish reflected pairing, collective phase identities and calibration conditions for a decaying multiplier. [Collective pairing](CollectiveCancellation.md) · [Decay](NormalizationDecay.md)
- [x] Construct signed cell rules and identify when spatial compatibility transfers to the spectral determinant. [Signed cells](SignedCells.md) · [Determinant transfer](DeterminantTransfer.md)
- [x] Reduce the interior moment condition and examine the relative quarter-turn. [Interior moments](InteriorMoments.md) · [Phase reconciliation](PhaseReconciliation.md)
- [x] Derive integer-$\pi$ resonances and the successive heat-cycle tests with their extra assumptions. [Integer cycles](IntegerPiCycles.md) · [Heat cycles](HeatCycles.md)
- [x] Prove conditional uniqueness under extra composition and scaling hypotheses. Distinguish separate refinements from the combined refinement. [Uniqueness](RefinementUniqueness.md) · [Composition](SuccessiveCompatibility.md)
- [x] Test the laws at levels 2, 3 and 6 and compose phases before integration. [Six cells](SixCellTest.md) · [Inside the integral](InsidePhase.md)

### Completion, Lemma 19 and translated offsets

- [x] Derive the polynomial completion correction and isolate the remaining logarithmic derivative residue condition. [Completion](CompletionCorrection.md) · [Residue lock](ResidueLock.md)
- [x] Distinguish the ordinary limit from the first-order pole coefficient and prove phase and scaled-limit tests for isolated modes. [Lemma 19](IndependentNormalization.md)
- [x] Account for normalization once in (5.6) and prove translated-lattice identities for arbitrary integer cell and real offset. [Independent normalization](IndependentNormalization.md)
- [x] Compute the offset average, reflected parity and relative phase conditions, including the gamma calibration and minus-$\pi$ test. [Offset analysis](RemainderOffsets.md)
- [x] Establish full-window resonance $L(2a)=n\pi$ and the implications for a candidate height. [Full-window cycles](IntegerPiCycles.md)

### Arithmetic and energy reductions

- [x] [NormalizedEnergy.lean](../lean/NormalizedEnergy.lean) — Prove the translated-cell energy criterion and the conditional equivalence for a complete signal and its tail. Exhibit why evenness is insufficient. [Analysis](NormalizedEnergy.md)
- [x] [ArithmeticGrowth.lean](../lean/ArithmeticGrowth.lean) — Define the pole and prime-power discrepancy, prove the residue cancellation and finite prime identity, and derive the growth rate and RH criteria under the stated inputs. [Analysis](ArithmeticEnergy.md)
- [x] [PrimeRefinement.lean](../lean/PrimeRefinement.lean) — Derive the second-difference primitive, nested refinement, triangle averaging and two-scale pole cancellation. [Analysis](PrimeRefinement.md)
- [x] [PrimeCrossTerms.lean](../lean/PrimeCrossTerms.lean) — Separate the diagonal and signed ordered pairs. Prove the diagonal bound and conditional dominance criterion. Show that averaging laws alone are insufficient. [Analysis](PrimeCrossTerms.md)
- [x] [PrimeJoint.lean](../lean/PrimeJoint.lean) — Control three translated errors by four cell energies and prove the conditional joint criterion. [Analysis](PrimeJoint.md)
- [x] [PrimeCorrelation.lean](../lean/PrimeCorrelation.lean) — Keep the exact correlations, factor the residual into incoming and outgoing edges, and derive the dominance threshold. [Analysis](PrimeCorrelation.md)
- [x] [PrimeSingle.lean](../lean/PrimeSingle.lean) — Reduce to the one-function test, prove `v_subexp_of_test` and conditional RH implications, and identify the extra premise for the converse. [Analysis](PrimeSingle.md)
- [x] [PrimeScale.lean](../lean/PrimeScale.lean) — Prove normalized dyadic composition, mean-square transport and a counterexample to universal same-window monotonicity. [Analysis](PrimeScale.md)
- [x] [PrimeLoss.lean](../lean/PrimeLoss.lean) — Prove nonnegative cycle losses, the accumulated loss identity and the exact remainder at arbitrary depth. The loss fraction alone does not close the bound. [Analysis](PrimeLoss.md)
- [x] [PrimeShift.lean](../lean/PrimeShift.lean) — Separate carried and entering energy, derive one-step and weighted tests, and prove `fresh_iff_control`. [Analysis](GammaCells.md)
- [x] [GammaCells.lean](../lean/GammaCells.lean) — Identify the calibrated lattice width and retention, prove unit phase and energy transport, and link the drift hypothesis to the existing implication. [Analysis](GammaCells.md)
- [x] [PrimeCycles.lean](../lean/PrimeCycles.lean) — Prove Parseval for the entering profiles, all-cycle equivalences, finite bands, conditional jump bounds and finite reduction. [Analysis](PrimeCycles.md)

### Folding, prime entry and three-scale errors

- [x] [PrimeFold.lean](../lean/PrimeFold.lean) — Prove the principal power $(-1)^i=e^{-\pi}$, reciprocal edges, unique midpoint, sibling ratio and normalized subdivision invariant. [Analysis](PrimeFold.md)
- [x] Derive the complementary shares, exact Fourier split and low-mode budget. Prove pointwise sign preservation and nonnegative total folded interference. [Sign check](../script/check_fold_sign.py)
- [x] Derive transfer of the mean and first two frequencies, including half-frequency samples, inherited shares and the exact loss identity. [Transfer check](../script/check_fold_transfer.py)
- [x] Double kernel and cell simultaneously. Prove the five-term interaction, its frequency multiplier, high-frequency suppression under the stated bounds and the calibrated cell-zero counterexample. [Joint check](../script/check_fold_joint.py)
- [x] Prove uniqueness of exact right-edge midpoint contact at fixed width, the outer prime ramps, their sign reversal across widths and the retained-prime cross-term threshold. [Entry check](../script/check_fold_entries.py)
- [x] Split the actual finite prime support and separate radial and phase errors. Prove `alignment_limit` from scaled limits and `rate_suffices` from a quantitative estimate. [Analysis](PrimeFold.md)
- [x] [PrimeError.lean](../lean/PrimeError.lean) — Express the signed prime discrepancy by a finite sum and a second difference, then factor two five-term steps through four adjacent samples. [Analysis](PrimeError.md)
- [x] Establish exact interior cancellation for the reciprocal weights, the correction in the original average, and the signed three-scale projection criterion. [Three-scale check](../script/check_prime_error.py)
- [x] Prove the endpoint ratio and energy recurrence, conditional geometric decay and the equivalence of bounded endpoint and outgoing energies. `endpoint_iff_rh` still requires the contour and higher-power inputs.
- [x] Project the endpoint gap and correction together. Prove `projected_gap_test` and `projected_gap_suffices`. The latter supplies the implication used in P1. [Endpoint check](../script/check_prime_endpoint.py)

### Restored prime powers

[FullPowers.lean](../lean/FullPowers.lean) · [Detailed analysis](FullPowers.md) · [Independent Fourier comparison](../script/check_full_powers.py)

- [x] Restore every $p^k$ with weight $\log p$ exactly once. Prove `restore`, `residual_restore` and `density_cancel`.
- [x] Prove the dyadic triangle identity, reciprocal edge identity, five-term step and composition through $d,2d,4d$ for the restored distribution.
- [x] Prove the weighted cancellation, unweighted correction and exact projection for the complete prime-power residual.
- [x] Prove the contraction criterion and sufficient implication. The premise remains open in P1-F.
- [x] Prove the zero-residue limit for the shifted full logarithmic derivative **given nonvanishing at one half**. See P3-F.
- [x] Prove that slow translation modes can grow through both steps. The written smooth-density example shows the limitation of symmetry alone.
- [x] Prove the full outgoing subexponential criterion under `ContourData` without a separate higher-power energy hypothesis.

### Signed correlations of prime powers

[PowerPairs.lean](../lean/PowerPairs.lean) · [Detailed analysis](PowerPairs.md) · [Numerical checks](../script/check_power_pairs.py)

- [x] For $d>0$, expand the actual Fourier coefficients using a common finite cutoff for the four children and parent.
- [x] Split the exact signed margin into the diagonal $D_n$, different powers of one prime $S_n$ and different bases $C_n$. Prove `base_test` and `eventual_pair_test`.
- [x] **Conditional.** Prove `centered_suffices` given $D_n-M_n\to0$, $S_n\to0$ and an eventual fixed positive lower bound on $C_n+M_n$.

### Analytic inputs

[AnalyticInputs.lean](../lean/AnalyticInputs.lean)

- [x] Prove that every nontrivial zero has $0<\Re s<1$ (`strip`), with no hypotheses.
- [x] Define the actual multiplicities `zeroMult`, prove they are positive and give the local factorization.
- [x] Reduce `ContourData h zeroMult` to A2 and A3 (`contour_of_inputs`).
- [x] **A2.1.** Prove $|\zeta(s)|\ge2-\pi^2/6>0$ for $\Re s\ge2$ (`zeta_lower_bound`), the lower bound Jensen's formula needs at the disc centres.
- [x] **A2.2.** [ZetaGrowth.lean](../lean/ZetaGrowth.lean): bound the trapezoid error $|T_n(s)|\le|s(s+1)|n^{-\sigma-2}/12$ (`trap_bound`), prove $\zeta(s)=1/(s-1)+1/2+\sum_n T_n(s)$ for $\Re s>1$ (`zeta_trap`), extend it to $\Re s>-1$, $|\Im s|>1/2$ (`zeta_eq_zetaTrap`) and derive $|\zeta(s)|\le C_\delta(1+|t|)^2$ (`zeta_growth`).
- [x] **A2.3.** [ZetaZeros.lean](../lean/ZetaZeros.lean): turn Jensen's formula into a weighted zero count for any analytic function (`jensen_count`) and apply it to ζ around $2+iT$ (`zero_count`).
- [x] **A2.4.** Prove `mass : Mass center zeroMult`. **A2 is complete**: `contour_of_tail` builds `ContourData h zeroMult` from the A3 tail estimate alone.
- [x] **A3.1.** [ZetaContour.lean](../lean/ZetaContour.lean): prove the Re s = 2 integral of the kernel against $-\zeta'/\zeta$ is the prime-power sum (`prime_line`), the term $I_2=-Q_h$ of ArithmeticEnergy.md, Section 1.
- [x] **A3.2.** [ZetaLogDeriv.lean](../lean/ZetaLogDeriv.lean): prove Landau's lemma for the logarithmic derivative (`landau`) and the two ζ′/ζ bounds the contour shift needs (`zeta_logDeriv_left`, `zeta_logDeriv_heights`).
- [x] **A3.3.** [ZetaResidue.lean](../lean/ZetaResidue.lean): prove the residue theorem for $-\zeta'/\zeta\cdot W_h\cdot e^{zt}$ on rectangles between zero-free heights (`zeta_rect`).
- [x] **A3.4.** [ZetaExplicit.lean](../lean/ZetaExplicit.lean): take the rectangle to the limit and prove the explicit formula (`explicit_formula`). **A3 is complete**: `contourData` proves `ContourData h zeroMult` unconditionally, and `edge_subexp_iff_rh` reduces RH to the edge estimate alone.
- [x] **A4.** [ZetaHigher.lean](../lean/ZetaHigher.lean): bound the higher prime powers uniformly (`higher_controlled`) and state the prime-only criterion with no other hypothesis (`primeOnly_iff_rh`).
- [x] **A5.1.** [ZetaFinal.lean](../lean/ZetaFinal.lean): the final theorems `rh_of_edge` and `rh_of_primeOnly` with one premise each, and `edge_exists_iff_rh`, `primeOnly_exists_iff_rh` showing that premise is equivalent to RH.

### Gamma calibration and joint mismatch

[GammaMismatch.lean](../lean/GammaMismatch.lean) · [Detailed analysis](GammaMismatch.md) · [Numerical verification](../script/check_gamma_mismatch.py)

- [x] Split the actual parent into inner and outer contributions and prove the joint energy identity including zero vectors.
- [x] Prove that the common Gamma phase preserves both costs and that the calibrated joint comparison is equivalent to P1-F. Relate the comparison to the signed distinct-prime test.
- [x] **Conditional.** Bound angular cost by the Gram determinant for nonpositive inner product. Derive eventual contraction from the three explicit hypotheses of `eventual_gram`.

### Evidence that has a different status

| Finding | Evidence | Remaining limitation |
|---|---|---|
| Relative magnitude agreement and phase opposition for $k=0,\pm1$ | [Written prime number theorem argument](PrimeFold.md) | The scaled limits are inputs in Lean. Relative convergence alone does not control absolute energy. |
| Nonvanishing RMS endpoint gap in the prime-only model | [Written prime-square argument](PrimeError.md) | The continuation and lower bound remain outside Lean. A raw gap tending to zero is not the current target. |
| 31 of 31 tested simultaneous comparisons decreased | [Finite prime calculations](../script/check_fold_joint.py) | A separate calibrated counterexample rules out a universal statement including the initial cell. |
| Ten three-scale upper bounds reached at most 10.69% of the fine average | [Numerical check](../script/check_prime_error.py) | This measures two translated groups on a finite sample. |
| Ten projected endpoint upper bounds reached at most 3.32% | [Numerical check](../script/check_prime_endpoint.py) | This measures the gap and interior correction on the same sample. An eventual bound is still needed. |
| The restored upper bound reached at most 0.165% of the full fine average in ten cells | [All-power test](../script/check_full_powers.py) | Both the numerator and denominator change. P1-F is open. |
| The restored logarithmic derivative lacks the prime-square subtraction pole | [Analytical derivation](FullPowers.md) | The local limit in Lean has a nonvanishing hypothesis. |
| A smooth oscillatory comparison measure violates eventual contraction | [Slow-mode example](FullPowers.md) | This rules out a deduction from the identities alone. It is not the prime-power measure. |
| $D_n=M_n+O_d(T^{-2})$ and $S_n=O_d(e^{-T})$ for $T=8dn$ | [Written estimates](PowerPairs.md) | The slope is positive for $0<d\le1/6$. Formalizing the estimates remains open. |
| All ten signed margins positive and distinct-base sums negative | [Pair checks](../script/check_power_pairs.py) | Finite evidence at $d=1/(2\pi)$. |
| Relative alignment at the reference width and a reweighted prime-support obstruction | [Written proof](OuterFold.md) · [Sensitivity test](../script/check_outer_fold.py) | The reweighted distribution differs from the actual von Mangoldt weights. P1-F remains open. |
| Joint cost and sufficient Gram bound below budget on 17 cells across four calibrations | [Numerical tests](../script/check_gamma_mismatch.py) | Finite floating-point evidence only. |

## Verification

The source tree contains **27 modules, 1066 named theorems and lemmas, and 841 explicit axiom reports**. Reports are selected checks and do not measure how close the project is to proving RH. Definitions and numerical tests are excluded from the declaration count.

On 16 December 2026, Lean compiled GammaMismatch against existing compiled dependencies. A combined Lean.CollectAxioms audit of 930 public declarations and the private helper punctured_open returned only propext, Classical.choice and Quot.sound. This checks dependencies of the statements and leaves explicit hypotheses in place. A clean rebuild was not performed. AnalyticInputs, ZetaGrowth, ZetaZeros, ZetaContour, ZetaLogDeriv, ZetaResidue, ZetaExplicit, ZetaHigher and ZetaFinal were compiled the same day and their fifty-four axiom reports list only the same three axioms. The same day the full check.cmd ran to completion through ZetaExplicit, and all 831 axiom reports it printed list only propext, Classical.choice and Quot.sound.

| Module | Named theorems and lemmas | Source axiom reports |
|---|---:|---:|
| [ZetaLean](../lean/ZetaLean.lean) | 537 | 473 |
| [NormalizedEnergy](../lean/NormalizedEnergy.lean) | 24 | 7 |
| [ArithmeticGrowth](../lean/ArithmeticGrowth.lean) | 23 | 8 |
| [PrimeRefinement](../lean/PrimeRefinement.lean) | 19 | 10 |
| [PrimeCrossTerms](../lean/PrimeCrossTerms.lean) | 22 | 15 |
| [PrimeJoint](../lean/PrimeJoint.lean) | 10 | 8 |
| [PrimeCorrelation](../lean/PrimeCorrelation.lean) | 14 | 13 |
| [PrimeSingle](../lean/PrimeSingle.lean) | 16 | 13 |
| [PrimeScale](../lean/PrimeScale.lean) | 22 | 14 |
| [PrimeLoss](../lean/PrimeLoss.lean) | 18 | 13 |
| [PrimeShift](../lean/PrimeShift.lean) | 12 | 12 |
| [GammaCells](../lean/GammaCells.lean) | 10 | 9 |
| [PrimeCycles](../lean/PrimeCycles.lean) | 25 | 24 |
| [PrimeFold](../lean/PrimeFold.lean) | 78 | 76 |
| [PrimeError](../lean/PrimeError.lean) | 51 | 42 |
| [FullPowers](../lean/FullPowers.lean) | 24 | 24 |
| [PowerPairs](../lean/PowerPairs.lean) | 14 | 14 |
| [GammaMismatch](../lean/GammaMismatch.lean) | 12 | 12 |
| [AnalyticInputs](../lean/AnalyticInputs.lean) | 12 | 6 |
| [ZetaGrowth](../lean/ZetaGrowth.lean) | 14 | 5 |
| [ZetaZeros](../lean/ZetaZeros.lean) | 9 | 6 |
| [ZetaContour](../lean/ZetaContour.lean) | 16 | 4 |
| [ZetaLogDeriv](../lean/ZetaLogDeriv.lean) | 14 | 8 |
| [ZetaResidue](../lean/ZetaResidue.lean) | 31 | 6 |
| [ZetaExplicit](../lean/ZetaExplicit.lean) | 23 | 9 |
| [ZetaHigher](../lean/ZetaHigher.lean) | 12 | 6 |
| [ZetaFinal](../lean/ZetaFinal.lean) | 4 | 4 |
| **Total** | **1066** | **841** |

### Updating this checklist

- [ ] After a proof change, run [check.cmd](../check.cmd) from the project directory and inspect each axiom report. See [verification instructions](../README.md#verification) for the pinned toolchain.
- [ ] For each new result, record its exact hypotheses, link the Lean declaration and dedicated analysis, and update the corresponding task. Keep numerical evidence separate.
- [ ] Refresh the module totals, declaration links and audit date. Keep the README summary short and link to this file.

## Declaration index

Expand any module for links to its named theorems and lemmas in source order. Line links refer to the source snapshot above. The index includes helper lemmas and counterexamples as well as the main implications.

<details>
<summary>ZetaLean.lean — 537 declarations</summary>

- [`root_pos`](../lean/ZetaLean.lean#L28) · [`root_eq`](../lean/ZetaLean.lean#L34) · [`stable_root`](../lean/ZetaLean.lean#L39) · [`c_pos`](../lean/ZetaLean.lean#L47) · [`height_pos`](../lean/ZetaLean.lean#L50) · [`decreasing`](../lean/ZetaLean.lean#L53)
- [`principal_mem`](../lean/ZetaLean.lean#L64) · [`c_principal`](../lean/ZetaLean.lean#L69) · [`roundtrip`](../lean/ZetaLean.lean#L73) · [`inverse`](../lean/ZetaLean.lean#L76) · [`unique_parameter`](../lean/ZetaLean.lean#L79) · [`periodic`](../lean/ZetaLean.lean#L83)
- [`branches`](../lean/ZetaLean.lean#L87) · [`excluded_branch`](../lean/ZetaLean.lean#L93) · [`line_re`](../lean/ZetaLean.lean#L109) · [`line_im`](../lean/ZetaLean.lean#L110) · [`eta_zero_iff`](../lean/ZetaLean.lean#L112) · [`balance`](../lean/ZetaLean.lean#L124)
- [`residual`](../lean/ZetaLean.lean#L128) · [`zeta_lattice_iff`](../lean/ZetaLean.lean#L132) · [`rh_iff_coverage`](../lean/ZetaLean.lean#L148) · [`bracket`](../lean/ZetaLean.lean#L167) · [`strip_balance`](../lean/ZetaLean.lean#L182) · [`angle_bounds`](../lean/ZetaLean.lean#L196)
- [`kernel_algebra`](../lean/ZetaLean.lean#L200) · [`factor_bound`](../lean/ZetaLean.lean#L215) · [`midpoint_lock`](../lean/ZetaLean.lean#L233) · [`lock_range`](../lean/ZetaLean.lean#L255) · [`balance_to_lock_iff`](../lean/ZetaLean.lean#L269) · [`stationary_at_zero`](../lean/ZetaLean.lean#L282)
- [`balance_to_lock_of_positive`](../lean/ZetaLean.lean#L293) · [`factor_anti`](../lean/ZetaLean.lean#L305) · [`phi_weight`](../lean/ZetaLean.lean#L314) · [`sign_reduction`](../lean/ZetaLean.lean#L335) · [`moment_positive`](../lean/ZetaLean.lean#L353) · [`theta_scalar_test`](../lean/ZetaLean.lean#L360)
- [`harmonic_eval`](../lean/ZetaLean.lean#L376) · [`reflected_eval`](../lean/ZetaLean.lean#L391) · [`reflected_lock`](../lean/ZetaLean.lean#L397) · [`ratio_eq`](../lean/ZetaLean.lean#L407) · [`integral_height`](../lean/ZetaLean.lean#L410) · [`integral_coordinates`](../lean/ZetaLean.lean#L414)
- [`integral_phi_iff`](../lean/ZetaLean.lean#L421) · [`integral_lattice`](../lean/ZetaLean.lean#L425) · [`integral_zeta_iff`](../lean/ZetaLean.lean#L429) · [`centered_odd`](../lean/ZetaLean.lean#L440) · [`cancellation_all`](../lean/ZetaLean.lean#L444) · [`centered_sample`](../lean/ZetaLean.lean#L448)
- [`cancellation_without_odd_vanishing`](../lean/ZetaLean.lean#L452) · [`torus_div_sin`](../lean/ZetaLean.lean#L467) · [`torus_height_readout`](../lean/ZetaLean.lean#L471) · [`torus_odd_ratio`](../lean/ZetaLean.lean#L478) · [`torus_normalized`](../lean/ZetaLean.lean#L486) · [`unit_even_forces_linear`](../lean/ZetaLean.lean#L495)
- [`unit_even_quotient_gap`](../lean/ZetaLean.lean#L503) · [`unit_even_excludes_harmonic`](../lean/ZetaLean.lean#L518) · [`log_from_quotient`](../lean/ZetaLean.lean#L540) · [`log_harmonic`](../lean/ZetaLean.lean#L545) · [`log_cancellation`](../lean/ZetaLean.lean#L549) · [`log_lock`](../lean/ZetaLean.lean#L556)
- [`cycle_phase`](../lean/ZetaLean.lean#L567) · [`cycle_node`](../lean/ZetaLean.lean#L571) · [`cycle_return_iff`](../lean/ZetaLean.lean#L578) · [`even_cycle_exists`](../lean/ZetaLean.lean#L595) · [`cycle_integral`](../lean/ZetaLean.lean#L608) · [`scale_reflection`](../lean/ZetaLean.lean#L622)
- [`scale_order`](../lean/ZetaLean.lean#L627) · [`scale_midpoint`](../lean/ZetaLean.lean#L632) · [`scale_lattice`](../lean/ZetaLean.lean#L636) · [`scale_integral`](../lean/ZetaLean.lean#L644) · [`scale_phase`](../lean/ZetaLean.lean#L648) · [`scale_reflected`](../lean/ZetaLean.lean#L653)
- [`scaled_zeta_iff`](../lean/ZetaLean.lean#L658) · [`scaled_sample_pair`](../lean/ZetaLean.lean#L665) · [`scaled_full_return`](../lean/ZetaLean.lean#L673) · [`cycle_cosine_pair`](../lean/ZetaLean.lean#L697) · [`pole_projection`](../lean/ZetaLean.lean#L706) · [`t5_cycle_projection`](../lean/ZetaLean.lean#L716)
- [`t5_full_return`](../lean/ZetaLean.lean#L727) · [`t5_scaled_iff`](../lean/ZetaLean.lean#L737) · [`t5_origin_even_iff`](../lean/ZetaLean.lean#L747) · [`even_tail_obstruction`](../lean/ZetaLean.lean#L756) · [`ksum_forced_kernel`](../lean/ZetaLean.lean#L770) · [`cotPair_line`](../lean/ZetaLean.lean#L787)
- [`ksum_incompatible`](../lean/ZetaLean.lean#L796) · [`ksum_modulus`](../lean/ZetaLean.lean#L808) · [`ksum_pair_iff`](../lean/ZetaLean.lean#L814) · [`half_angle_integral`](../lean/ZetaLean.lean#L829) · [`half_angle_coeff`](../lean/ZetaLean.lean#L836) · [`t5_every_node_iff`](../lean/ZetaLean.lean#L844)
- [`half_angle_height_iff`](../lean/ZetaLean.lean#L859) · [`t5_height_test`](../lean/ZetaLean.lean#L873) · [`half_ksum`](../lean/ZetaLean.lean#L882) · [`normalized_unique`](../lean/ZetaLean.lean#L893) · [`normalized_height`](../lean/ZetaLean.lean#L909) · [`balanced_cosine`](../lean/ZetaLean.lean#L915)
- [`normalized_midpoint_iff`](../lean/ZetaLean.lean#L921) · [`angular_odd`](../lean/ZetaLean.lean#L932) · [`normalized_t5`](../lean/ZetaLean.lean#L937) · [`t5_shift`](../lean/ZetaLean.lean#L944) · [`entireXi_agrees`](../lean/ZetaLean.lean#L961) · [`entireXi_diff`](../lean/ZetaLean.lean#L968)
- [`xi_endpoint_regular`](../lean/ZetaLean.lean#L973) · [`endpoint_integrand_regular`](../lean/ZetaLean.lean#L979) · [`single_wave_forces_zero_sine`](../lean/ZetaLean.lean#L998) · [`quotient_limit`](../lean/ZetaLean.lean#L1030) · [`ResidueLimit.times`](../lean/ZetaLean.lean#L1042) · [`cot_quot`](../lean/ZetaLean.lean#L1052)
- [`denom_slope`](../lean/ZetaLean.lean#L1056) · [`bare_residues`](../lean/ZetaLean.lean#L1066) · [`xiSlope_opposite`](../lean/ZetaLean.lean#L1087) · [`contour_residues`](../lean/ZetaLean.lean#L1106) · [`gamma_cot_link`](../lean/ZetaLean.lean#L1119) · [`realMode_eq`](../lean/ZetaLean.lean#L1138)
- [`projected_balance`](../lean/ZetaLean.lean#L1147) · [`projected_unique`](../lean/ZetaLean.lean#L1159) · [`half_pi_no_weight`](../lean/ZetaLean.lean#L1167) · [`endpoint_odd`](../lean/ZetaLean.lean#L1175) · [`complete_cancel_iff`](../lean/ZetaLean.lean#L1186) · [`cycle_tail_iff`](../lean/ZetaLean.lean#L1193)
- [`mode_cycle_cancel`](../lean/ZetaLean.lean#L1207) · [`forced_tail_samples`](../lean/ZetaLean.lean#L1211) · [`first_half_turn`](../lean/ZetaLean.lean#L1217) · [`original_grid_test`](../lean/ZetaLean.lean#L1227) · [`example_shape`](../lean/ZetaLean.lean#L1244) · [`example_mode`](../lean/ZetaLean.lean#L1254)
- [`scaled_grid_insufficient`](../lean/ZetaLean.lean#L1261) · [`zero_sum_test`](../lean/ZetaLean.lean#L1271) · [`t5_origin_symmetry`](../lean/ZetaLean.lean#L1288) · [`joint_rigidity`](../lean/ZetaLean.lean#L1298) · [`refinement_unique`](../lean/ZetaLean.lean#L1338) · [`refined_iff_global`](../lean/ZetaLean.lean#L1363)
- [`refined_iff_reflection`](../lean/ZetaLean.lean#L1372) · [`refined_iff_period`](../lean/ZetaLean.lean#L1388) · [`refined_first_test`](../lean/ZetaLean.lean#L1398) · [`refined_mode_iff`](../lean/ZetaLean.lean#L1405) · [`cycle_refinement_counterexample`](../lean/ZetaLean.lean#L1413) · [`refined_other_terms`](../lean/ZetaLean.lean#L1420)
- [`refined_zero_sum`](../lean/ZetaLean.lean#L1427) · [`wave_projection`](../lean/ZetaLean.lean#L1437) · [`integral_projection`](../lean/ZetaLean.lean#L1449) · [`refinement_H3`](../lean/ZetaLean.lean#L1474) · [`nonzero_midpoint_blocks_refinements`](../lean/ZetaLean.lean#L1493) · [`mode_residual`](../lean/ZetaLean.lean#L1507)
- [`bisect_phase`](../lean/ZetaLean.lean#L1519) · [`quarter_repeat`](../lean/ZetaLean.lean#L1526) · [`quarter_product`](../lean/ZetaLean.lean#L1539) · [`bisect_kernel`](../lean/ZetaLean.lean#L1555) · [`principal_cos_ne`](../lean/ZetaLean.lean#L1564) · [`zero_quarter_cycles`](../lean/ZetaLean.lean#L1582)
- [`quarter_factor`](../lean/ZetaLean.lean#L1600) · [`quarter_height`](../lean/ZetaLean.lean#L1620) · [`quarter_detect`](../lean/ZetaLean.lean#L1638) · [`bare_pair_quarter`](../lean/ZetaLean.lean#L1646) · [`quarter_zero_sum_iff`](../lean/ZetaLean.lean#L1659) · [`quarter_compensation_iff`](../lean/ZetaLean.lean#L1673)
- [`t5_quarter_spectrum`](../lean/ZetaLean.lean#L1684) · [`t5_quarter_cancel_iff`](../lean/ZetaLean.lean#L1707) · [`quarter_grid_insufficient`](../lean/ZetaLean.lean#L1722) · [`quarter_split_obstruction`](../lean/ZetaLean.lean#L1742) · [`fe_cosine`](../lean/ZetaLean.lean#L1762) · [`fe_sine`](../lean/ZetaLean.lean#L1767)
- [`figure_one_pair`](../lean/ZetaLean.lean#L1774) · [`fe_zero_obstruction`](../lean/ZetaLean.lean#L1782) · [`scaled_cot_fe`](../lean/ZetaLean.lean#L1791) · [`variable_pair_fe`](../lean/ZetaLean.lean#L1802) · [`phase2_lattice`](../lean/ZetaLean.lean#L1824) · [`window2_normalized`](../lean/ZetaLean.lean#L1834)
- [`phase_derivative_odd`](../lean/ZetaLean.lean#L1847) · [`odd_phase_weight`](../lean/ZetaLean.lean#L1858) · [`phase_weight_parts`](../lean/ZetaLean.lean#L1872) · [`derivative_spectral_term`](../lean/ZetaLean.lean#L1897) · [`xiSlope_reflect`](../lean/ZetaLean.lean#L1920) · [`phase_xi_even`](../lean/ZetaLean.lean#L1933)
- [`phase_ratio_test`](../lean/ZetaLean.lean#L1939) · [`phase_interpolation_obstruction`](../lean/ZetaLean.lean#L1949) · [`xiPhase_reflect`](../lean/ZetaLean.lean#L1968) · [`xiSegment_reflect`](../lean/ZetaLean.lean#L1979) · [`xiSegment_limit`](../lean/ZetaLean.lean#L1994) · [`zeroWave_pair`](../lean/ZetaLean.lean#L2005)
- [`zeroWave_pair_test`](../lean/ZetaLean.lean#L2014) · [`xi_zero_reflected`](../lean/ZetaLean.lean#L2030) · [`xi_remainder_test`](../lean/ZetaLean.lean#L2038) · [`xi_interpolation_cancel`](../lean/ZetaLean.lean#L2056) · [`phaseWeight_conj`](../lean/ZetaLean.lean#L2082) · [`zeroWave_partner`](../lean/ZetaLean.lean#L2096)
- [`spectralCut_phase`](../lean/ZetaLean.lean#L2109) · [`spectrum_limit_phase`](../lean/ZetaLean.lean#L2122) · [`spatialPhase_separate`](../lean/ZetaLean.lean#L2134) · [`collective_balance_iff`](../lean/ZetaLean.lean#L2146) · [`collective_remainder_iff`](../lean/ZetaLean.lean#L2164) · [`collective_real_value`](../lean/ZetaLean.lean#L2185)
- [`collective_quarter_real`](../lean/ZetaLean.lean#L2196) · [`smoothN_product`](../lean/ZetaLean.lean#L2220) · [`smoothN_midpoint`](../lean/ZetaLean.lean#L2236) · [`imaginary_pair_real`](../lean/ZetaLean.lean#L2248) · [`pairSize_strict`](../lean/ZetaLean.lean#L2260) · [`pairSize_gap`](../lean/ZetaLean.lean#L2276)
- [`gaussianMass_pos`](../lean/ZetaLean.lean#L2292) · [`calibrated_gap`](../lean/ZetaLean.lean#L2297) · [`gap_limit_ne_zero`](../lean/ZetaLean.lean#L2304) · [`two_sample_mix`](../lean/ZetaLean.lean#L2321) · [`tail_preserves_gap`](../lean/ZetaLean.lean#L2325) · [`cell_midpoint`](../lean/ZetaLean.lean#L2350)
- [`cell_even`](../lean/ZetaLean.lean#L2356) · [`cell_sign`](../lean/ZetaLean.lean#L2363) · [`cell_derivative`](../lean/ZetaLean.lean#L2370) · [`cell_phase`](../lean/ZetaLean.lean#L2385) · [`cell_node`](../lean/ZetaLean.lean#L2395) · [`cell_integral`](../lean/ZetaLean.lean#L2406)
- [`cell_two_three`](../lean/ZetaLean.lean#L2419) · [`cell_compatibility`](../lean/ZetaLean.lean#L2427) · [`all_cell_obstruction`](../lean/ZetaLean.lean#L2435) · [`gaussShift_pos`](../lean/ZetaLean.lean#L2457) · [`signedMass_pos`](../lean/ZetaLean.lean#L2468) · [`exact_row_transfer`](../lean/ZetaLean.lean#L2483)
- [`cell_transfer_defect`](../lean/ZetaLean.lean#L2491) · [`spectral_defect_iff`](../lean/ZetaLean.lean#L2499) · [`spectral_mix_iff`](../lean/ZetaLean.lean#L2504) · [`spatial_kernel_transfer_iff`](../lean/ZetaLean.lean#L2516) · [`spectral_minor_sum`](../lean/ZetaLean.lean#L2539) · [`crossMode_negative`](../lean/ZetaLean.lean#L2551)
- [`spectral_det_negative`](../lean/ZetaLean.lean#L2561) · [`determinant_tail_bound`](../lean/ZetaLean.lean#L2585) · [`finite_interior_parts`](../lean/ZetaLean.lean#L2608) · [`finite_interior_zero_iff`](../lean/ZetaLean.lean#L2619) · [`interior_line_im`](../lean/ZetaLean.lean#L2629) · [`interior_resonance`](../lean/ZetaLean.lean#L2650)
- [`interior_two_modes`](../lean/ZetaLean.lean#L2671) · [`universal_transfer_iff`](../lean/ZetaLean.lean#L2675) · [`lock_product`](../lean/ZetaLean.lean#L2708) · [`lock_components`](../lean/ZetaLean.lean#L2714) · [`lock_cell_integral`](../lean/ZetaLean.lean#L2721) · [`lock_derivative`](../lean/ZetaLean.lean#L2747)
- [`lock_spectral_weight`](../lean/ZetaLean.lean#L2756) · [`lock_Pf_Re`](../lean/ZetaLean.lean#L2762) · [`lock_mix_value`](../lean/ZetaLean.lean#L2770) · [`lock_mix_silent`](../lean/ZetaLean.lean#L2780) · [`turn_lattice_step`](../lean/ZetaLean.lean#L2801) · [`first_step_even_harmonic`](../lean/ZetaLean.lean#L2808)
- [`turnQ_identity`](../lean/ZetaLean.lean#L2815) · [`turn_preserves_profile`](../lean/ZetaLean.lean#L2821) · [`turn_plus_silent`](../lean/ZetaLean.lean#L2827) · [`turn_weight_neg`](../lean/ZetaLean.lean#L2832) · [`lockTotal_deriv`](../lean/ZetaLean.lean#L2844) · [`rephased_nonzero`](../lean/ZetaLean.lean#L2853)
- [`common_phase_iff`](../lean/ZetaLean.lean#L2866) · [`two_outputs`](../lean/ZetaLean.lean#L2871) · [`matched_outputs`](../lean/ZetaLean.lean#L2875) · [`resonance_real_zero`](../lean/ZetaLean.lean#L2899) · [`resonance_imag`](../lean/ZetaLean.lean#L2916) · [`integer_pi_resonance`](../lean/ZetaLean.lean#L2938)
- [`third_cycle`](../lean/ZetaLean.lean#L2950) · [`ten_pi_resonance`](../lean/ZetaLean.lean#L2957) · [`third_height`](../lean/ZetaLean.lean#L2963) · [`third_height_ne_frequency`](../lean/ZetaLean.lean#L2967) · [`cycle_angle_readout`](../lean/ZetaLean.lean#L2981) · [`cycle_gamma_test`](../lean/ZetaLean.lean#L2988)
- [`order_pos`](../lean/ZetaLean.lean#L3021) · [`sampled_bounds`](../lean/ZetaLean.lean#L3023) · [`sampled_angle_limit`](../lean/ZetaLean.lean#L3037) · [`sampled_height_limit`](../lean/ZetaLean.lean#L3050) · [`cycle_zero_limit_iff`](../lean/ZetaLean.lean#L3063) · [`cycle_mid_angle`](../lean/ZetaLean.lean#L3083)
- [`cycle_heat_eq`](../lean/ZetaLean.lean#L3098) · [`heat_window_eq`](../lean/ZetaLean.lean#L3108) · [`heat_score_identity`](../lean/ZetaLean.lean#L3116) · [`heat_score_one_iff`](../lean/ZetaLean.lean#L3122) · [`heat_refinement_limit`](../lean/ZetaLean.lean#L3140) · [`heat_successive_gap`](../lean/ZetaLean.lean#L3148)
- [`heat_cycle_selection`](../lean/ZetaLean.lean#L3153) · [`cycle_curvature`](../lean/ZetaLean.lean#L3170) · [`cycle_steps_limit`](../lean/ZetaLean.lean#L3185) · [`cycle_heat_reciprocal`](../lean/ZetaLean.lean#L3194) · [`cycle_heat_top`](../lean/ZetaLean.lean#L3204) · [`heat_dilate`](../lean/ZetaLean.lean#L3216)
- [`heat_scale_unique`](../lean/ZetaLean.lean#L3225) · [`rate_unique`](../lean/ZetaLean.lean#L3240) · [`character_exp`](../lean/ZetaLean.lean#L3264) · [`mellin_weight_unique`](../lean/ZetaLean.lean#L3283) · [`mixed_heat_reciprocal`](../lean/ZetaLean.lean#L3305) · [`mixed_heat_top`](../lean/ZetaLean.lean#L3315)
- [`bent_reflection`](../lean/ZetaLean.lean#L3324) · [`bent_not_additive`](../lean/ZetaLean.lean#L3327) · [`bent_weight_reflection`](../lean/ZetaLean.lean#L3332) · [`phase_grid_shift`](../lean/ZetaLean.lean#L3338) · [`symmetric_stencil`](../lean/ZetaLean.lean#L3346) · [`normalized_generator`](../lean/ZetaLean.lean#L3351)
- [`mixed_refines`](../lean/ZetaLean.lean#L3366) · [`mixed_not_semigroup`](../lean/ZetaLean.lean#L3372) · [`bent_weight_differs`](../lean/ZetaLean.lean#L3387) · [`mixed_has_sum`](../lean/ZetaLean.lean#L3393) · [`heat_reciprocal_standard`](../lean/ZetaLean.lean#L3402) · [`mode_exponential`](../lean/ZetaLean.lean#L3408)
- [`cycle_damping_unique`](../lean/ZetaLean.lean#L3443) · [`fold_mn`](../lean/ZetaLean.lean#L3496) · [`adjacent_fixed`](../lean/ZetaLean.lean#L3502) · [`integer_blocks`](../lean/ZetaLean.lean#L3509) · [`time_from_adjacent`](../lean/ZetaLean.lean#L3519) · [`spectral_from_adjacent`](../lean/ZetaLean.lean#L3548)
- [`square_response`](../lean/ZetaLean.lean#L3576) · [`clock_from_cells`](../lean/ZetaLean.lean#L3580) · [`clock_mn`](../lean/ZetaLean.lean#L3586) · [`linear_clock_also_composes`](../lean/ZetaLean.lean#L3588) · [`fold_path_insufficient`](../lean/ZetaLean.lean#L3592) · [`nested_nodes`](../lean/ZetaLean.lean#L3599)
- [`embedded_node`](../lean/ZetaLean.lean#L3603) · [`first_from_two`](../lean/ZetaLean.lean#L3612) · [`time_from_two`](../lean/ZetaLean.lean#L3637) · [`spectral_from_two`](../lean/ZetaLean.lean#L3649) · [`row_transfer_iff`](../lean/ZetaLean.lean#L3664) · [`spatial_without_transfer`](../lean/ZetaLean.lean#L3674)
- [`lattice_clock`](../lean/ZetaLean.lean#L3680) · [`mellin_from_rows`](../lean/ZetaLean.lean#L3687) · [`damping_from_rows`](../lean/ZetaLean.lean#L3695) · [`six_half`](../lean/ZetaLean.lean#L3745) · [`six_primitive`](../lean/ZetaLean.lean#L3751) · [`six_profile`](../lean/ZetaLean.lean#L3762)
- [`six_derivative`](../lean/ZetaLean.lean#L3771) · [`six_spatial`](../lean/ZetaLean.lean#L3780) · [`six_mass`](../lean/ZetaLean.lean#L3794) · [`six_mass_values`](../lean/ZetaLean.lean#L3816) · [`six_cos_int`](../lean/ZetaLean.lean#L3840) · [`six_pair`](../lean/ZetaLean.lean#L3855)
- [`six_signal`](../lean/ZetaLean.lean#L3874) · [`six_signal_even`](../lean/ZetaLean.lean#L3901) · [`six_signal_values`](../lean/ZetaLean.lean#L3907) · [`six_ratios`](../lean/ZetaLean.lean#L3922) · [`six_folds`](../lean/ZetaLean.lean#L3941) · [`six_weighted_failure`](../lean/ZetaLean.lean#L3947)
- [`six_offset_failure`](../lean/ZetaLean.lean#L3963) · [`six_mode_failure`](../lean/ZetaLean.lean#L3980) · [`six_phase_fixed`](../lean/ZetaLean.lean#L3990) · [`six_cont`](../lean/ZetaLean.lean#L4000) · [`six_row`](../lean/ZetaLean.lean#L4004) · [`six_actual_row`](../lean/ZetaLean.lean#L4018)
- [`six_weighted_cell`](../lean/ZetaLean.lean#L4028) · [`six_first_cell`](../lean/ZetaLean.lean#L4061) · [`six_normalized`](../lean/ZetaLean.lean#L4079) · [`six_weighted_236`](../lean/ZetaLean.lean#L4094) · [`inside_phase_eq`](../lean/ZetaLean.lean#L4134) · [`inside_nested`](../lean/ZetaLean.lean#L4144)
- [`inside_weight_eq`](../lean/ZetaLean.lean#L4152) · [`inside_shared_row`](../lean/ZetaLean.lean#L4157) · [`inside_signal_eq`](../lean/ZetaLean.lean#L4165) · [`inside_harmonics`](../lean/ZetaLean.lean#L4169) · [`inside_three_row`](../lean/ZetaLean.lean#L4174) · [`inside_nontrivial`](../lean/ZetaLean.lean#L4182)
- [`inside_cell_eq`](../lean/ZetaLean.lean#L4191) · [`inside_cell_negative`](../lean/ZetaLean.lean#L4201) · [`inside_scaling_failure`](../lean/ZetaLean.lean#L4206) · [`inside_not_multiplicative`](../lean/ZetaLean.lean#L4213) · [`phased_primitive_cell`](../lean/ZetaLean.lean#L4220) · [`phased_primitive_grid`](../lean/ZetaLean.lean#L4246)
- [`inside_curvature`](../lean/ZetaLean.lean#L4256) · [`inside_curvature_scale`](../lean/ZetaLean.lean#L4270) · [`phase_damping_eq`](../lean/ZetaLean.lean#L4278) · [`phase_damping_scale`](../lean/ZetaLean.lean#L4284) · [`phase_damping_limit`](../lean/ZetaLean.lean#L4291) · [`phase_damping_sum`](../lean/ZetaLean.lean#L4296)
- [`pole_factor_deriv`](../lean/ZetaLean.lean#L4328) · [`xi_product_deriv`](../lean/ZetaLean.lean#L4332) · [`completion_correction_eq`](../lean/ZetaLean.lean#L4341) · [`completion_correction_line`](../lean/ZetaLean.lean#L4351) · [`xi_punctured_nonzero`](../lean/ZetaLean.lean#L4359) · [`completion_correction_limit`](../lean/ZetaLean.lean#L4369)
- [`correction_no_residue`](../lean/ZetaLean.lean#L4381) · [`xi_simple_pole_limit`](../lean/ZetaLean.lean#L4387) · [`xi_only_endpoint`](../lean/ZetaLean.lean#L4393) · [`completion_pole_pair`](../lean/ZetaLean.lean#L4396) · [`completion_split`](../lean/ZetaLean.lean#L4404) · [`scaled_xi_residue`](../lean/ZetaLean.lean#L4411)
- [`correction_grid_from_slopes`](../lean/ZetaLean.lean#L4427) · [`six_primitive_transform`](../lean/ZetaLean.lean#L4435) · [`xi_only_transform_remainder`](../lean/ZetaLean.lean#L4456) · [`six_derivative_transform`](../lean/ZetaLean.lean#L4462) · [`six_explicit_integrand`](../lean/ZetaLean.lean#L4478) · [`corrected_synthesis_mode`](../lean/ZetaLean.lean#L4487)
- [`centered_fourier_analysis`](../lean/ZetaLean.lean#L4499) · [`analysis_frequency_iff`](../lean/ZetaLean.lean#L4508) · [`same_variable_obstruction`](../lean/ZetaLean.lean#L4523) · [`six_formula_ratio_iff`](../lean/ZetaLean.lean#L4536) · [`correction_lock_iff`](../lean/ZetaLean.lean#L4569) · [`correction_pair`](../lean/ZetaLean.lean#L4574)
- [`xi_order_residue`](../lean/ZetaLean.lean#L4579) · [`lambda_same_residue`](../lean/ZetaLean.lean#L4616) · [`six_moment_cont`](../lean/ZetaLean.lean#L4637) · [`pair_residues`](../lean/ZetaLean.lean#L4647) · [`sin_moment_relation`](../lean/ZetaLean.lean#L4683) · [`moment_expansion`](../lean/ZetaLean.lean#L4716)
- [`moment_polynomial`](../lean/ZetaLean.lean#L4732) · [`center_sq_im`](../lean/ZetaLean.lean#L4750) · [`jump_ne_offline`](../lean/ZetaLean.lean#L4755) · [`moment_ne_offline`](../lean/ZetaLean.lean#L4765) · [`residue_skew_identity`](../lean/ZetaLean.lean#L4782) · [`residue_skew_lock`](../lean/ZetaLean.lean#L4797)
- [`residue_formula56_iff`](../lean/ZetaLean.lean#L4813) · [`moment_reflection`](../lean/ZetaLean.lean#L4821) · [`reflected_skew`](../lean/ZetaLean.lean#L4837) · [`conjugate_skew`](../lean/ZetaLean.lean#L4844) · [`candidate56_reflection`](../lean/ZetaLean.lean#L4851) · [`remainder_reflection`](../lean/ZetaLean.lean#L4857)
- [`candidate56_ratio`](../lean/ZetaLean.lean#L4873) · [`strip_zero_xi`](../lean/ZetaLean.lean#L4881) · [`nonreal_zero_test`](../lean/ZetaLean.lean#L4887) · [`continuous_numerator_lock`](../lean/ZetaLean.lean#L4896) · [`continuous_numerator_silent`](../lean/ZetaLean.lean#L4905) · [`lambda_residue_lock`](../lean/ZetaLean.lean#L4919)
- [`correction_pair_refinement`](../lean/ZetaLean.lean#L4925) · [`reflected_pair_not_lock`](../lean/ZetaLean.lean#L4930) · [`window_fourier_cont`](../lean/ZetaLean.lean#L4974) · [`regular_residue_zero`](../lean/ZetaLean.lean#L4980) · [`ratio56_local_limit`](../lean/ZetaLean.lean#L4986) · [`regular_ratio_derivative`](../lean/ZetaLean.lean#L4994)
- [`window_ratio_at_zero`](../lean/ZetaLean.lean#L5004) · [`window_mode_residue`](../lean/ZetaLean.lean#L5017) · [`window_both_silent`](../lean/ZetaLean.lean#L5027) · [`meromorphic_restore`](../lean/ZetaLean.lean#L5044) · [`residue_weighted_sum`](../lean/ZetaLean.lean#L5055) · [`normalized_residue_pair`](../lean/ZetaLean.lean#L5060)
- [`normalized_residue_56`](../lean/ZetaLean.lean#L5066) · [`normalized_residue_common`](../lean/ZetaLean.lean#L5082) · [`residue_skew_common`](../lean/ZetaLean.lean#L5087) · [`skew_decay_suppresses_both`](../lean/ZetaLean.lean#L5094) · [`pole_observation`](../lean/ZetaLean.lean#L5122) · [`mode_height`](../lean/ZetaLean.lean#L5134)
- [`window_height_from_limits`](../lean/ZetaLean.lean#L5144) · [`phase_test_formula`](../lean/ZetaLean.lean#L5167) · [`phase_test_lock`](../lean/ZetaLean.lean#L5181) · [`phase_refine`](../lean/ZetaLean.lean#L5200) · [`phase_refine_twice`](../lean/ZetaLean.lean#L5208) · [`phase_reciprocal`](../lean/ZetaLean.lean#L5212)
- [`phase_refinement_counterexample`](../lean/ZetaLean.lean#L5218) · [`window_phase_from_limits`](../lean/ZetaLean.lean#L5232) · [`phase_test_slope`](../lean/ZetaLean.lean#L5250) · [`scaled_phase_limit`](../lean/ZetaLean.lean#L5273) · [`scaled_phase_lock`](../lean/ZetaLean.lean#L5294) · [`scaled_phase_factor`](../lean/ZetaLean.lean#L5305)
- [`varying_phase_lock`](../lean/ZetaLean.lean#L5314) · [`six_scaled_phase_lock`](../lean/ZetaLean.lean#L5338) · [`window_scaled_phase`](../lean/ZetaLean.lean#L5353) · [`tapered_phase_limit`](../lean/ZetaLean.lean#L5371) · [`tapered_phase_lock`](../lean/ZetaLean.lean#L5387) · [`six_spatial_limit`](../lean/ZetaLean.lean#L5405)
- [`six_spatial_probe`](../lean/ZetaLean.lean#L5420) · [`amplitude_calibrated`](../lean/ZetaLean.lean#L5449) · [`observed_mode_unique`](../lean/ZetaLean.lean#L5460) · [`observed_phase_limit`](../lean/ZetaLean.lean#L5470) · [`six_input_continuous`](../lean/ZetaLean.lean#L5486) · [`six_input_phase_limit`](../lean/ZetaLean.lean#L5491)
- [`second_taper_changes_mode`](../lean/ZetaLean.lean#L5497) · [`six_amplitude_normalized_once`](../lean/ZetaLean.lean#L5509) · [`six_first_order_observation`](../lean/ZetaLean.lean#L5523) · [`lattice_substep`](../lean/ZetaLean.lean#L5553) · [`isolated_mode_translate`](../lean/ZetaLean.lean#L5559) · [`mode_local_power`](../lean/ZetaLean.lean#L5564)
- [`translated_phase_limit`](../lean/ZetaLean.lean#L5572) · [`local_phase_exact`](../lean/ZetaLean.lean#L5581) · [`local_phase_moving_limit`](../lean/ZetaLean.lean#L5588) · [`local_phase_limit`](../lean/ZetaLean.lean#L5595) · [`local_phase_lock`](../lean/ZetaLean.lean#L5600) · [`local_phase_average`](../lean/ZetaLean.lean#L5607)
- [`offset_average_lock`](../lean/ZetaLean.lean#L5612) · [`isolated_offsets_agree`](../lean/ZetaLean.lean#L5623) · [`all_offsets_probe`](../lean/ZetaLean.lean#L5628) · [`observed_offset_limit`](../lean/ZetaLean.lean#L5649) · [`translated_transfer`](../lean/ZetaLean.lean#L5663) · [`mirrored_phase_limit`](../lean/ZetaLean.lean#L5675)
- [`lattice_mirror`](../lean/ZetaLean.lean#L5683) · [`every_offset_lock`](../lean/ZetaLean.lean#L5691) · [`local_phase_ratio`](../lean/ZetaLean.lean#L5728) · [`remainder_phase_change`](../lean/ZetaLean.lean#L5737) · [`remainder_change_add`](../lean/ZetaLean.lean#L5749) · [`remainder_offset_identity`](../lean/ZetaLean.lean#L5758)
- [`remainder_three_parts`](../lean/ZetaLean.lean#L5770) · [`proportional_remainder`](../lean/ZetaLean.lean#L5776) · [`real_phase_ratio`](../lean/ZetaLean.lean#L5782) · [`real_offset_limit`](../lean/ZetaLean.lean#L5791) · [`local_phase_integrable`](../lean/ZetaLean.lean#L5821) · [`real_mode_correction`](../lean/ZetaLean.lean#L5834)
- [`carrier_phase_zero`](../lean/ZetaLean.lean#L5858) · [`constant_remainder_factor`](../lean/ZetaLean.lean#L5870) · [`constant_remainder_example`](../lean/ZetaLean.lean#L5879) · [`complete_offset_criterion`](../lean/ZetaLean.lean#L5892) · [`real_cell_response`](../lean/ZetaLean.lean#L5942) · [`real_energy_limit`](../lean/ZetaLean.lean#L5972)
- [`mode_energy_ratio`](../lean/ZetaLean.lean#L5979) · [`mode_energy_limit`](../lean/ZetaLean.lean#L5989) · [`six_cell_response`](../lean/ZetaLean.lean#L5996) · [`complete_response_split`](../lean/ZetaLean.lean#L6011) · [`oddPart5_zero_iff`](../lean/ZetaLean.lean#L6039) · [`parity_sum5`](../lean/ZetaLean.lean#L6049)
- [`real_correction_zero`](../lean/ZetaLean.lean#L6057) · [`stepDeriv5_cont`](../lean/ZetaLean.lean#L6079) · [`stepDeriv5_eq`](../lean/ZetaLean.lean#L6085) · [`stepCorrection5_eq`](../lean/ZetaLean.lean#L6101) · [`shiftedMean5_integer`](../lean/ZetaLean.lean#L6124) · [`shiftedMean5_limit`](../lean/ZetaLean.lean#L6129)
- [`reflected_derivative5`](../lean/ZetaLean.lean#L6174) · [`correctionSlope5_odd`](../lean/ZetaLean.lean#L6180) · [`mirror_cells5`](../lean/ZetaLean.lean#L6192) · [`parity_pair_limit`](../lean/ZetaLean.lean#L6199) · [`parity_slots_probe`](../lean/ZetaLean.lean#L6233) · [`parity_centered_limit`](../lean/ZetaLean.lean#L6260)
- [`parity_excludes_common_target`](../lean/ZetaLean.lean#L6275) · [`real_energy_difference5`](../lean/ZetaLean.lean#L6292) · [`reflection_gap5`](../lean/ZetaLean.lean#L6323) · [`critical_gap5`](../lean/ZetaLean.lean#L6328) · [`phaseModel5_deriv`](../lean/ZetaLean.lean#L6344) · [`modelRest5_deriv`](../lean/ZetaLean.lean#L6353)
- [`phaseModel5_sym`](../lean/ZetaLean.lean#L6357) · [`modelRest5_parity`](../lean/ZetaLean.lean#L6361) · [`modelSlope5_value`](../lean/ZetaLean.lean#L6367) · [`modelMean5_limit`](../lean/ZetaLean.lean#L6381) · [`modelMean5_any`](../lean/ZetaLean.lean#L6405) · [`line_sine5`](../lean/ZetaLean.lean#L6421)
- [`screenshot_strict5`](../lean/ZetaLean.lean#L6427) · [`cycle_scale5`](../lean/ZetaLean.lean#L6447) · [`same_gamma_any_phase5`](../lean/ZetaLean.lean#L6455) · [`screenshot_midpoint5`](../lean/ZetaLean.lean#L6464) · [`phaseModel5_decomposition`](../lean/ZetaLean.lean#L6474) · [`calibrated_resonance_scale5`](../lean/ZetaLean.lean#L6482)
- [`midpoint_resonance_match5`](../lean/ZetaLean.lean#L6488) · [`window_cycle_even`](../lean/ZetaLean.lean#L6514) · [`window_cycle_profile`](../lean/ZetaLean.lean#L6519) · [`window_cycle_endpoints`](../lean/ZetaLean.lean#L6526) · [`window_weight_formula`](../lean/ZetaLean.lean#L6536) · [`window_weight_scale`](../lean/ZetaLean.lean#L6546)
- [`window_cot_deriv`](../lean/ZetaLean.lean#L6556) · [`window_height_decreasing`](../lean/ZetaLean.lean#L6573) · [`first_window_frequency`](../lean/ZetaLean.lean#L6597) · [`all_window_cycles_any_phase`](../lean/ZetaLean.lean#L6612) · [`window_frequency_unique`](../lean/ZetaLean.lean#L6620) · [`first_weight_match`](../lean/ZetaLean.lean#L6632)
- [`full_window_resonance`](../lean/ZetaLean.lean#L6638) · [`full_window_scale`](../lean/ZetaLean.lean#L6643) · [`first_window_midpoint_match`](../lean/ZetaLean.lean#L6649)

</details>

<details>
<summary>NormalizedEnergy.lean — 24 declarations</summary>

- [`weight_ne`](../lean/NormalizedEnergy.lean#L22) · [`control_of_bound`](../lean/NormalizedEnergy.lean#L36) · [`control_sub`](../lean/NormalizedEnergy.lean#L46) · [`complete_iff`](../lean/NormalizedEnergy.lean#L67) · [`block_diff`](../lean/NormalizedEnergy.lean#L82) · [`block_bound`](../lean/NormalizedEnergy.lean#L105)
- [`transform_analytic`](../lean/NormalizedEnergy.lean#L130) · [`punctured_open`](../lean/NormalizedEnergy.lean#L144) (private) · [`continue_poles`](../lean/NormalizedEnergy.lean#L158) · [`local_poles`](../lean/NormalizedEnergy.lean#L195) · [`modes_control`](../lean/NormalizedEnergy.lean#L245) · [`no_right_pole`](../lean/NormalizedEnergy.lean#L261)
- [`wave_laplace`](../lean/NormalizedEnergy.lean#L288) · [`initial_of_strip`](../lean/NormalizedEnergy.lean#L327) · [`mass_escape`](../lean/NormalizedEnergy.lean#L388) · [`mass_separated`](../lean/NormalizedEnergy.lean#L399) · [`mass_coeff`](../lean/NormalizedEnergy.lean#L417) · [`reflect_point`](../lean/NormalizedEnergy.lean#L450)
- [`rh_iff_energy`](../lean/NormalizedEnergy.lean#L471) · [`control_add`](../lean/NormalizedEnergy.lean#L508) · [`rh_iff_complete`](../lean/NormalizedEnergy.lean#L516) · [`rh_iff_tail`](../lean/NormalizedEnergy.lean#L525) · [`control_left`](../lean/NormalizedEnergy.lean#L537) · [`even_uncontrolled`](../lean/NormalizedEnergy.lean#L547)

</details>

<details>
<summary>ArithmeticGrowth.lean — 23 declarations</summary>

- [`energy_nonneg`](../lean/ArithmeticGrowth.lean#L21) · [`damp_cont`](../lean/ArithmeticGrowth.lean#L24) · [`damp_norm`](../lean/ArithmeticGrowth.lean#L28) · [`damp_of_rate`](../lean/ArithmeticGrowth.lean#L33) · [`undamp_of_control`](../lean/ArithmeticGrowth.lean#L57) · [`damp_control`](../lean/ArithmeticGrowth.lean#L75)
- [`damp_sub`](../lean/ArithmeticGrowth.lean#L82) · [`damp_signal`](../lean/ArithmeticGrowth.lean#L88) · [`shift_sep`](../lean/ArithmeticGrowth.lean#L99) · [`primeSum_finite`](../lean/ArithmeticGrowth.lean#L119) · [`continuous_discrepancy`](../lean/ArithmeticGrowth.lean#L130) · [`arithmetic_rate_iff`](../lean/ArithmeticGrowth.lean#L156)
- [`arithmetic_subexp_iff_rh`](../lean/ArithmeticGrowth.lean#L206) · [`slope_nonneg`](../lean/ArithmeticGrowth.lean#L233) · [`rate_of_slope`](../lean/ArithmeticGrowth.lean#L236) · [`slope_of_rate`](../lean/ArithmeticGrowth.lean#L246) · [`arithmetic_growth`](../lean/ArithmeticGrowth.lean#L270) · [`zeta_log_residue`](../lean/ArithmeticGrowth.lean#L309)
- [`weighted_pole_cancels`](../lean/ArithmeticGrowth.lean#L344) · [`contour_of_left`](../lean/ArithmeticGrowth.lean#L374) · [`rate_add_controlled`](../lean/ArithmeticGrowth.lean#L385) · [`primeOnly_finite`](../lean/ArithmeticGrowth.lean#L408) · [`primeOnly_subexp_iff_rh`](../lean/ArithmeticGrowth.lean#L432)

</details>

<details>
<summary>PrimeRefinement.lean — 19 declarations</summary>

- [`telescope`](../lean/PrimeRefinement.lean#L14) · [`second_pairs`](../lean/PrimeRefinement.lean#L24) · [`nested_pairs`](../lean/PrimeRefinement.lean#L43) · [`hinge_second`](../lean/PrimeRefinement.lean#L53) · [`primitive_finite`](../lean/PrimeRefinement.lean#L66) · [`prime_second`](../lean/PrimeRefinement.lean#L75)
- [`pole_second`](../lean/PrimeRefinement.lean#L91) · [`primitive_second`](../lean/PrimeRefinement.lean#L106) · [`pairs_mul`](../lean/PrimeRefinement.lean#L121) · [`prime_refine`](../lean/PrimeRefinement.lean#L127) · [`prime_successive`](../lean/PrimeRefinement.lean#L143) · [`prime_dyadic`](../lean/PrimeRefinement.lean#L148)
- [`weight_double`](../lean/PrimeRefinement.lean#L160) · [`contrast_cancel`](../lean/PrimeRefinement.lean#L169) · [`sinh_ne_of_re`](../lean/PrimeRefinement.lean#L175) · [`contrast_detects`](../lean/PrimeRefinement.lean#L183) · [`primes_finite`](../lean/PrimeRefinement.lean#L210) · [`primes_refine`](../lean/PrimeRefinement.lean#L214)
- [`primes_successive`](../lean/PrimeRefinement.lean#L234)

</details>

<details>
<summary>PrimeCrossTerms.lean — 22 declarations</summary>

- [`square_pairs`](../lean/PrimeCrossTerms.lean#L14) · [`contrast_finite`](../lean/PrimeCrossTerms.lean#L22) · [`term_cont`](../lean/PrimeCrossTerms.lean#L41) · [`contrast_energy`](../lean/PrimeCrossTerms.lean#L47) · [`sparse_pairs`](../lean/PrimeCrossTerms.lean#L70) · [`integrated_pairs`](../lean/PrimeCrossTerms.lean#L107)
- [`linear_subexp`](../lean/PrimeCrossTerms.lean#L125) · [`cross_iff`](../lean/PrimeCrossTerms.lean#L141) · [`cutoff_gt`](../lean/PrimeCrossTerms.lean#L171) · [`tent_bound`](../lean/PrimeCrossTerms.lean#L176) · [`term_square`](../lean/PrimeCrossTerms.lean#L182) · [`diag_bound`](../lean/PrimeCrossTerms.lean#L225)
- [`diagonal_subexp`](../lean/PrimeCrossTerms.lean#L256) · [`prime_cross_criterion`](../lean/PrimeCrossTerms.lean#L273) · [`sign_suffices`](../lean/PrimeCrossTerms.lean#L283) · [`sign_of_bounded`](../lean/PrimeCrossTerms.lean#L293) · [`sector_split`](../lean/PrimeCrossTerms.lean#L312) · [`fine_identity`](../lean/PrimeCrossTerms.lean#L341)
- [`dominance_iff_fine`](../lean/PrimeCrossTerms.lean#L349) · [`dominance_suffices`](../lean/PrimeCrossTerms.lean#L364) · [`flat_average`](../lean/PrimeCrossTerms.lean#L373) · [`flat_obstruction`](../lean/PrimeCrossTerms.lean#L383)

</details>

<details>
<summary>PrimeJoint.lean — 10 declarations</summary>

- [`continuous_prime_error`](../lean/PrimeJoint.lean#L8) · [`centered_three`](../lean/PrimeJoint.lean#L28) · [`continuous_residual`](../lean/PrimeJoint.lean#L35) · [`three_bound`](../lean/PrimeJoint.lean#L40) · [`fine_cell_bound`](../lean/PrimeJoint.lean#L53) · [`split_energy`](../lean/PrimeJoint.lean#L76)
- [`joint_bound`](../lean/PrimeJoint.lean#L100) · [`dominance_of_joint`](../lean/PrimeJoint.lean#L106) · [`joint_subexp_iff`](../lean/PrimeJoint.lean#L118) · [`joint_iff_rh`](../lean/PrimeJoint.lean#L158)

</details>

<details>
<summary>PrimeCorrelation.lean — 14 declarations</summary>

- [`reciprocal_weights`](../lean/PrimeCorrelation.lean#L11) · [`oriented_expand`](../lean/PrimeCorrelation.lean#L27) · [`reversed_difference`](../lean/PrimeCorrelation.lean#L33) · [`reversal_boundary`](../lean/PrimeCorrelation.lean#L40) · [`reciprocal_residual`](../lean/PrimeCorrelation.lean#L53) · [`edge_lag`](../lean/PrimeCorrelation.lean#L58)
- [`polarization`](../lean/PrimeCorrelation.lean#L68) · [`exact_edge_energy`](../lean/PrimeCorrelation.lean#L74) · [`dominance_iff_corr`](../lean/PrimeCorrelation.lean#L93) · [`edges_prime_only`](../lean/PrimeCorrelation.lean#L101) · [`symmetric_correlation`](../lean/PrimeCorrelation.lean#L116) · [`symmetric_signs`](../lean/PrimeCorrelation.lean#L124)
- [`correlation_margin`](../lean/PrimeCorrelation.lean#L133) · [`dominance_of_edges`](../lean/PrimeCorrelation.lean#L148)

</details>

<details>
<summary>PrimeSingle.lean — 16 declarations</summary>

- [`single_window`](../lean/PrimeSingle.lean#L12) · [`v_cont`](../lean/PrimeSingle.lean#L23) · [`v_subexp_of_test`](../lean/PrimeSingle.lean#L28) · [`v_control`](../lean/PrimeSingle.lean#L50) · [`exponent_lt`](../lean/PrimeSingle.lean#L74) · [`v_detects`](../lean/PrimeSingle.lean#L80)
- [`v_strip`](../lean/PrimeSingle.lean#L89) · [`v_mass`](../lean/PrimeSingle.lean#L94) · [`v_modes`](../lean/PrimeSingle.lean#L105) · [`v_implies_rh`](../lean/PrimeSingle.lean#L135) · [`v_test_implies_rh`](../lean/PrimeSingle.lean#L197) · [`v_control_of_rh`](../lean/PrimeSingle.lean#L204)
- [`v_test_of_control`](../lean/PrimeSingle.lean#L211) · [`v_test_iff_rh`](../lean/PrimeSingle.lean#L236) · [`v_subexp_iff_rh`](../lean/PrimeSingle.lean#L246) · [`v_control_iff_rh`](../lean/PrimeSingle.lean#L254)

</details>

<details>
<summary>PrimeScale.lean — 22 declarations</summary>

- [`forward_double`](../lean/PrimeScale.lean#L23) · [`v_double`](../lean/PrimeScale.lean#L29) · [`normV_double`](../lean/PrimeScale.lean#L38) · [`normV_quarter`](../lean/PrimeScale.lean#L52) · [`window_shift`](../lean/PrimeScale.lean#L62) · [`mix_loss`](../lean/PrimeScale.lean#L68)
- [`window_mix`](../lean/PrimeScale.lean#L74) · [`CoversV.shift`](../lean/PrimeScale.lean#L103) · [`CoversV.mix`](../lean/PrimeScale.lean#L111) · [`CoversV.mid`](../lean/PrimeScale.lean#L125) · [`CoversV.step`](../lean/PrimeScale.lean#L129) · [`normV_cont`](../lean/PrimeScale.lean#L137)
- [`mean_step`](../lean/PrimeScale.lean#L144) · [`liftE_mono`](../lean/PrimeScale.lean#L151) · [`three_scale_chain`](../lean/PrimeScale.lean#L163) · [`scaleMean_raw`](../lean/PrimeScale.lean#L178) · [`liftV_constant`](../lean/PrimeScale.lean#L188) · [`log_margin`](../lean/PrimeScale.lean#L200)
- [`only_two`](../lean/PrimeScale.lean#L207) · [`isolated_value`](../lean/PrimeScale.lean#L215) · [`small_increase`](../lean/PrimeScale.lean#L240) · [`prime_scale_counterexample`](../lean/PrimeScale.lean#L279)

</details>

<details>
<summary>PrimeLoss.lean — 18 declarations</summary>

- [`level_pos`](../lean/PrimeLoss.lean#L12) · [`bring_sub`](../lean/PrimeLoss.lean#L22) · [`bring_mono`](../lean/PrimeLoss.lean#L34) · [`budget_mono`](../lean/PrimeLoss.lean#L42) · [`affine_shift`](../lean/PrimeLoss.lean#L55) · [`affine_mix`](../lean/PrimeLoss.lean#L61)
- [`affine_step`](../lean/PrimeLoss.lean#L84) · [`affine_cycles`](../lean/PrimeLoss.lean#L97) · [`exact_spread`](../lean/PrimeLoss.lean#L110) · [`loss_step`](../lean/PrimeLoss.lean#L131) · [`loss_nonneg`](../lean/PrimeLoss.lean#L141) · [`accumulated_loss`](../lean/PrimeLoss.lean#L149)
- [`loss_fraction`](../lean/PrimeLoss.lean#L161) · [`original_units`](../lean/PrimeLoss.lean#L178) · [`exact_remainder`](../lean/PrimeLoss.lean#L189) · [`loss_iff_v`](../lean/PrimeLoss.lean#L201) · [`loss_implies_rh`](../lean/PrimeLoss.lean#L209) · [`loss_iff_rh`](../lean/PrimeLoss.lean#L214)

</details>

<details>
<summary>PrimeShift.lean — 12 declarations</summary>

- [`overlap_range`](../lean/PrimeShift.lean#L17) · [`incoming_fine`](../lean/PrimeShift.lean#L20) · [`next_cell`](../lean/PrimeShift.lean#L30) · [`carried_le`](../lean/PrimeShift.lean#L41) · [`next_upper`](../lean/PrimeShift.lean#L45) · [`next_criterion`](../lean/PrimeShift.lean#L50)
- [`drift_suffices`](../lean/PrimeShift.lean#L57) · [`fresh_iff_control`](../lean/PrimeShift.lean#L91) · [`fresh_iff_rh`](../lean/PrimeShift.lean#L109) · [`weighted_update`](../lean/PrimeShift.lean#L130) · [`weighted_excess`](../lean/PrimeShift.lean#L141) · [`weighted_suffices`](../lean/PrimeShift.lean#L151)

</details>

<details>
<summary>GammaCells.lean — 10 declarations</summary>

- [`gamma_width`](../lean/GammaCells.lean#L12) · [`gamma_width_pos`](../lean/GammaCells.lean#L16) · [`retention_decreases`](../lean/GammaCells.lean#L21) · [`gamma_lattice`](../lean/GammaCells.lean#L33) · [`gamma_next`](../lean/GammaCells.lean#L39) · [`gamma_unit`](../lean/GammaCells.lean#L47)
- [`gamma_shift_energy`](../lean/GammaCells.lean#L51) · [`gamma_drift_suffices`](../lean/GammaCells.lean#L69) · [`gamma_drift_implies_rh`](../lean/GammaCells.lean#L74) · [`gamma_drift_iff_rh`](../lean/GammaCells.lean#L79)

</details>

<details>
<summary>PrimeCycles.lean — 25 declarations</summary>

- [`cycle_integral`](../lean/PrimeCycles.lean#L12) · [`cycle_parseval`](../lean/PrimeCycles.lean#L20) · [`fine_parseval`](../lean/PrimeCycles.lean#L61) · [`fresh_parseval`](../lean/PrimeCycles.lean#L68) · [`cycle_nonneg`](../lean/PrimeCycles.lean#L72) · [`cycle_lower`](../lean/PrimeCycles.lean#L76)
- [`cycle_carrier`](../lean/PrimeCycles.lean#L88) · [`cycle_projection`](../lean/PrimeCycles.lean#L98) · [`projection_power`](../lean/PrimeCycles.lean#L107) · [`constant_cycle`](../lean/PrimeCycles.lean#L113) · [`cycle_bound_iff`](../lean/PrimeCycles.lean#L117) · [`cycle_drift`](../lean/PrimeCycles.lean#L125)
- [`all_cycles_iff_fresh`](../lean/PrimeCycles.lean#L135) · [`all_cycles_iff_rh`](../lean/PrimeCycles.lean#L139) · [`band_step`](../lean/PrimeCycles.lean#L157) · [`band_upper`](../lean/PrimeCycles.lean#L179) · [`finite_cycle_drift`](../lean/PrimeCycles.lean#L209) · [`jump_sq`](../lean/PrimeCycles.lean#L228)
- [`jump_tail`](../lean/PrimeCycles.lean#L246) · [`jump_upper`](../lean/PrimeCycles.lean#L262) · [`lower_cycle_margin`](../lean/PrimeCycles.lean#L283) · [`weighted_cycle_test`](../lean/PrimeCycles.lean#L291) · [`band_block`](../lean/PrimeCycles.lean#L304) · [`small_edge`](../lean/PrimeCycles.lean#L314)
- [`finite_reduction`](../lean/PrimeCycles.lean#L332)

</details>

<details>
<summary>PrimeFold.lean — 78 declarations</summary>

- [`principal_fold`](../lean/PrimeFold.lean#L10) · [`imaginary_carrier`](../lean/PrimeFold.lean#L15) · [`fold_edges`](../lean/PrimeFold.lean#L23) · [`fold_reciprocal`](../lean/PrimeFold.lean#L27) · [`fold_balance`](../lean/PrimeFold.lean#L32) · [`reciprocal_mode`](../lean/PrimeFold.lean#L37)
- [`pure_mode`](../lean/PrimeFold.lean#L41) · [`share_sum`](../lean/PrimeFold.lean#L55) · [`split_coeff`](../lean/PrimeFold.lean#L63) · [`split_power`](../lean/PrimeFold.lean#L84) · [`low_exact`](../lean/PrimeFold.lean#L95) · [`low_upper`](../lean/PrimeFold.lean#L109)
- [`fold_threshold`](../lean/PrimeFold.lean#L115) · [`fold_drift`](../lean/PrimeFold.lean#L120) · [`edge_cross_re`](../lean/PrimeFold.lean#L150) · [`edge_cross_sign`](../lean/PrimeFold.lean#L158) · [`share_continuous`](../lean/PrimeFold.lean#L165) · [`edge_cross_sum`](../lean/PrimeFold.lean#L169)
- [`edge_total_nonneg`](../lean/PrimeFold.lean#L189) · [`residual_cont`](../lean/PrimeFold.lean#L199) · [`folded_dominance`](../lean/PrimeFold.lean#L210) · [`folded_suffices`](../lean/PrimeFold.lean#L223) · [`edge_share_crossing`](../lean/PrimeFold.lean#L230) · [`edge_pair_sign`](../lean/PrimeFold.lean#L239)
- [`edge_children`](../lean/PrimeFold.lean#L259) · [`freq_integer`](../lean/PrimeFold.lean#L268) · [`freq_split`](../lean/PrimeFold.lean#L278) · [`residual_transfer`](../lean/PrimeFold.lean#L308) · [`first_transfer`](../lean/PrimeFold.lean#L325) · [`mean_transfer`](../lean/PrimeFold.lean#L333)
- [`second_transfer`](../lean/PrimeFold.lean#L341) · [`negative_transfer`](../lean/PrimeFold.lean#L352) · [`transfer_pair`](../lean/PrimeFold.lean#L370) · [`transfer_odd`](../lean/PrimeFold.lean#L379) · [`transfer_energy`](../lean/PrimeFold.lean#L383) · [`transfer_contraction_iff`](../lean/PrimeFold.lean#L393)
- [`inherited_fold`](../lean/PrimeFold.lean#L402) · [`sibling_ratio`](../lean/PrimeFold.lean#L422) · [`normalized_step`](../lean/PrimeFold.lean#L428) · [`double_middle`](../lean/PrimeFold.lean#L436) · [`residual_double`](../lean/PrimeFold.lean#L458) · [`simultaneous_transfer`](../lean/PrimeFold.lean#L467)
- [`simultaneous_balance`](../lean/PrimeFold.lean#L479) · [`entry_pos`](../lean/PrimeFold.lean#L501) · [`entry_calibrated`](../lean/PrimeFold.lean#L505) · [`before_two`](../lean/PrimeFold.lean#L524) · [`entry_fine_zero`](../lean/PrimeFold.lean#L531) · [`entry_children`](../lean/PrimeFold.lean#L538)
- [`entry_parent`](../lean/PrimeFold.lean#L558) · [`entry_mean_pos`](../lean/PrimeFold.lean#L578) · [`calibrated_increase`](../lean/PrimeFold.lean#L604) · [`five_mode`](../lean/PrimeFold.lean#L625) · [`high_gain`](../lean/PrimeFold.lean#L637) · [`low_gain`](../lean/PrimeFold.lean#L647)
- [`hit_geometry`](../lean/PrimeFold.lean#L658) · [`prime_log_multiple`](../lean/PrimeFold.lean#L664) · [`hit_unique`](../lean/PrimeFold.lean#L676) · [`hit_no_double`](../lean/PrimeFold.lean#L688) · [`eventually_no_hit`](../lean/PrimeFold.lean#L702) · [`hit_track`](../lean/PrimeFold.lean#L712)
- [`hit_sign_change`](../lean/PrimeFold.lean#L734) · [`outer_distance`](../lean/PrimeFold.lean#L757) · [`outer_ramp`](../lean/PrimeFold.lean#L766) · [`outer_nonneg`](../lean/PrimeFold.lean#L782) · [`outer_pair`](../lean/PrimeFold.lean#L791) · [`outer_reversal`](../lean/PrimeFold.lean#L798)
- [`hit_two_sum`](../lean/PrimeFold.lean#L830) · [`gamma_no_hit`](../lean/PrimeFold.lean#L839) · [`three_split`](../lean/PrimeFold.lean#L852) · [`entry_budget`](../lean/PrimeFold.lean#L861) · [`part_cont`](../lean/PrimeFold.lean#L889) · [`actual_parts`](../lean/PrimeFold.lean#L894)
- [`polar_split`](../lean/PrimeFold.lean#L920) · [`phase_nonneg`](../lean/PrimeFold.lean#L927) · [`actual_polar_budget`](../lean/PrimeFold.lean#L940) · [`alignment_limit`](../lean/PrimeFold.lean#L949) · [`relative_power`](../lean/PrimeFold.lean#L962) · [`rate_suffices`](../lean/PrimeFold.lean#L967)

</details>

<details>
<summary>PrimeError.lean — 51 declarations</summary>

- [`theta_finite`](../lean/PrimeError.lean#L10) · [`theta_primitive`](../lean/PrimeError.lean#L16) · [`theta_residual`](../lean/PrimeError.lean#L20) · [`block_value`](../lean/PrimeError.lean#L28) · [`one_stage`](../lean/PrimeError.lean#L38) · [`adjacent_flank`](../lean/PrimeError.lean#L46)
- [`signed_three_scale`](../lean/PrimeError.lean#L53) · [`signed_block`](../lean/PrimeError.lean#L59) · [`exact_block_cancel`](../lean/PrimeError.lean#L66) · [`scale_gain_pos`](../lean/PrimeError.lean#L72) · [`flank_constant`](../lean/PrimeError.lean#L76) · [`flank_bound`](../lean/PrimeError.lean#L82)
- [`flank_cont`](../lean/PrimeError.lean#L123) · [`four_cont`](../lean/PrimeError.lean#L127) · [`projected_flank`](../lean/PrimeError.lean#L133) · [`projected_three`](../lean/PrimeError.lean#L160) · [`projected_bound`](../lean/PrimeError.lean#L177) · [`block_suffices`](../lean/PrimeError.lean#L187)
- [`block_edges`](../lean/PrimeError.lean#L204) · [`weighted_edges`](../lean/PrimeError.lean#L212) · [`interior_factor`](../lean/PrimeError.lean#L221) · [`signed_sides`](../lean/PrimeError.lean#L236) · [`three_scale_criterion`](../lean/PrimeError.lean#L244) · [`two_norm_bound`](../lean/PrimeError.lean#L257)
- [`side_bound`](../lean/PrimeError.lean#L261) · [`side_suffices`](../lean/PrimeError.lean#L271) · [`endpoint_ratio`](../lean/PrimeError.lean#L288) · [`gamma_endpoint`](../lean/PrimeError.lean#L294) · [`ratio_range`](../lean/PrimeError.lean#L300) · [`gap_weighted`](../lean/PrimeError.lean#L304)
- [`block_gap`](../lean/PrimeError.lean#L313) · [`gap_cont`](../lean/PrimeError.lean#L321) · [`input_cont`](../lean/PrimeError.lean#L326) · [`ratio_ne`](../lean/PrimeError.lean#L331) · [`endpoint_mix`](../lean/PrimeError.lean#L334) · [`zero_window`](../lean/PrimeError.lean#L340)
- [`shift_four`](../lean/PrimeError.lean#L344) · [`endpoint_energy`](../lean/PrimeError.lean#L352) · [`control_factor`](../lean/PrimeError.lean#L361) · [`gap_of_control`](../lean/PrimeError.lean#L370) · [`control_of_gap`](../lean/PrimeError.lean#L379) · [`endpoint_control_iff`](../lean/PrimeError.lean#L406)
- [`endpoint_iff_rh`](../lean/PrimeError.lean#L410) · [`gap_energy`](../lean/PrimeError.lean#L426) · [`endpoint_step`](../lean/PrimeError.lean#L437) · [`endpoint_geometric`](../lean/PrimeError.lean#L450) · [`endpoint_wave_floor`](../lean/PrimeError.lean#L466) · [`flank_add`](../lean/PrimeError.lean#L481)
- [`gap_projected`](../lean/PrimeError.lean#L486) · [`projected_gap_test`](../lean/PrimeError.lean#L506) · [`projected_gap_suffices`](../lean/PrimeError.lean#L514)

</details>

<details>
<summary>FullPowers.lean — 24 declarations</summary>

- [`restore`](../lean/FullPowers.lean#L10) · [`split_error`](../lean/FullPowers.lean#L14) · [`mass_cont`](../lean/FullPowers.lean#L19) · [`term_double`](../lean/FullPowers.lean#L26) · [`mass_double`](../lean/FullPowers.lean#L37) · [`residual_restore`](../lean/FullPowers.lean#L54)
- [`density_cancel`](../lean/FullPowers.lean#L60) · [`centered`](../lean/FullPowers.lean#L70) · [`edge_discrepancy`](../lean/FullPowers.lean#L77) · [`edge_cont`](../lean/FullPowers.lean#L83) · [`reciprocal`](../lean/FullPowers.lean#L88) · [`five_step`](../lean/FullPowers.lean#L96)
- [`step`](../lean/FullPowers.lean#L105) · [`compose`](../lean/FullPowers.lean#L113) · [`weighted`](../lean/FullPowers.lean#L124) · [`unweighted`](../lean/FullPowers.lean#L132) · [`projected`](../lean/FullPowers.lean#L143) · [`exact_test`](../lean/FullPowers.lean#L158)
- [`sufficient`](../lean/FullPowers.lean#L166) · [`edge_implies_rh`](../lean/FullPowers.lean#L184) · [`edge_subexp_iff`](../lean/FullPowers.lean#L247) · [`full_log_regular`](../lean/FullPowers.lean#L260) · [`positive_shift_gain`](../lean/FullPowers.lean#L277) · [`slow_mode_growth`](../lean/FullPowers.lean#L282)

</details>

<details>
<summary>PowerPairs.lean — 14 declarations</summary>

- [`atom_cont`](../lean/PowerPairs.lean#L14) · [`finite_residual`](../lean/PowerPairs.lean#L18) · [`finite_modes`](../lean/PowerPairs.lean#L27) · [`complex_pairs`](../lean/PowerPairs.lean#L50) · [`power_pairs`](../lean/PowerPairs.lean#L57) · [`common_cutoff`](../lean/PowerPairs.lean#L69)
- [`signed_margin`](../lean/PowerPairs.lean#L78) · [`split_margin`](../lean/PowerPairs.lean#L103) · [`pair_test`](../lean/PowerPairs.lean#L110) · [`eventual_pair_test`](../lean/PowerPairs.lean#L115) · [`base_split`](../lean/PowerPairs.lean#L128) · [`base_test`](../lean/PowerPairs.lean#L139)
- [`correlation_suffices`](../lean/PowerPairs.lean#L145) · [`centered_suffices`](../lean/PowerPairs.lean#L154)

</details>

<details>
<summary>GammaMismatch.lean — 12 declarations</summary>

- [`pack_power`](../lean/GammaMismatch.lean#L14) · [`parent_parts`](../lean/GammaMismatch.lean#L29) · [`joint`](../lean/GammaMismatch.lean#L44) · [`angular_nonneg`](../lean/GammaMismatch.lean#L48) · [`gamma_rotation`](../lean/GammaMismatch.lean#L56) · [`mismatch_energy`](../lean/GammaMismatch.lean#L68)
- [`gamma_test`](../lean/GammaMismatch.lean#L72) · [`signed_test`](../lean/GammaMismatch.lean#L79) · [`angular_gram`](../lean/GammaMismatch.lean#L85) · [`gram_bounds`](../lean/GammaMismatch.lean#L90) · [`gram_suffices`](../lean/GammaMismatch.lean#L99) · [`eventual_gram`](../lean/GammaMismatch.lean#L106)

</details>

<details>
<summary>AnalyticInputs.lean — 12 declarations</summary>

- [`zero_re_pos`](../lean/AnalyticInputs.lean#L23) · [`zero_re_lt_one`](../lean/AnalyticInputs.lean#L80) · [`strip`](../lean/AnalyticInputs.lean#L86) · [`zeta_analyticOnNhd`](../lean/AnalyticInputs.lean#L94) · [`compl_one_preconnected`](../lean/AnalyticInputs.lean#L99) · [`zeta_order_ne_top`](../lean/AnalyticInputs.lean#L105)
- [`zeroMult_pos`](../lean/AnalyticInputs.lean#L114) · [`zeroMult_spec`](../lean/AnalyticInputs.lean#L125) · [`zeta_lower_const_pos`](../lean/AnalyticInputs.lean#L134) · [`zeta_lower_bound`](../lean/AnalyticInputs.lean#L139) · [`zeta_lower_pos`](../lean/AnalyticInputs.lean#L171) · [`contour_of_inputs`](../lean/AnalyticInputs.lean#L178)

</details>

<details>
<summary>ZetaGrowth.lean — 14 declarations</summary>

- [`hasDerivAt_rpowC`](../lean/ZetaGrowth.lean#L22) · [`hasDerivAt_prim`](../lean/ZetaGrowth.lean#L33) · [`trap_bound`](../lean/ZetaGrowth.lean#L43) · [`summable_shift_rpow`](../lean/ZetaGrowth.lean#L130) · [`trap_le`](../lean/ZetaGrowth.lean#L138) · [`trap_summable`](../lean/ZetaGrowth.lean#L142)
- [`prim_tendsto`](../lean/ZetaGrowth.lean#L150) · [`zeta_trap`](../lean/ZetaGrowth.lean#L163) · [`trap_differentiableAt`](../lean/ZetaGrowth.lean#L221) · [`zetaTrap_differentiableAt`](../lean/ZetaGrowth.lean#L235) · [`zeta_eqOn`](../lean/ZetaGrowth.lean#L290) · [`zeta_eq_zetaTrap`](../lean/ZetaGrowth.lean#L305)
- [`zeta_growth`](../lean/ZetaGrowth.lean#L339) · [`zeta_growth_strip`](../lean/ZetaGrowth.lean#L401)

</details>

<details>
<summary>ZetaZeros.lean — 9 declarations</summary>

- [`re_im_close`](../lean/ZetaZeros.lean#L20) · [`ne_one_of_close`](../lean/ZetaZeros.lean#L24) · [`jensen_count`](../lean/ZetaZeros.lean#L33) · [`zero_count`](../lean/ZetaZeros.lean#L115) · [`divisor_eq_order`](../lean/ZetaZeros.lean#L208) · [`low_zeros_bound`](../lean/ZetaZeros.lean#L218)
- [`band_bound`](../lean/ZetaZeros.lean#L266) · [`mass`](../lean/ZetaZeros.lean#L311) · [`contour_of_tail`](../lean/ZetaZeros.lean#L407)

</details>

<details>
<summary>ZetaContour.lean — 16 declarations</summary>

- [`tri_continuous`](../lean/ZetaContour.lean#L26) · [`tri_eq_zero`](../lean/ZetaContour.lean#L29) · [`hasDerivAt_expw`](../lean/ZetaContour.lean#L32) · [`tri_interval`](../lean/ZetaContour.lean#L43) · [`tri_laplace`](../lean/ZetaContour.lean#L124) · [`norm_sinh_le`](../lean/ZetaContour.lean#L162)
- [`weight_line_bound`](../lean/ZetaContour.lean#L171) · [`weight_line_ne`](../lean/ZetaContour.lean#L209) · [`weight_line_continuous`](../lean/ZetaContour.lean#L215) · [`weight_line_integrable`](../lean/ZetaContour.lean#L228) · [`tri_inversion`](../lean/ZetaContour.lean#L243) · [`line_integrable`](../lean/ZetaContour.lean#L290)
- [`zL_re`](../lean/ZetaContour.lean#L305) · [`vm_eq`](../lean/ZetaContour.lean#L311) · [`lineTerm_eq`](../lean/ZetaContour.lean#L318) · [`prime_line`](../lean/ZetaContour.lean#L341)

</details>

<details>
<summary>ZetaLogDeriv.lean — 14 declarations</summary>

- [`borel_caratheodory`](../lean/ZetaLogDeriv.lean#L22) · [`factor_zeros`](../lean/ZetaLogDeriv.lean#L113) · [`logDeriv_factored`](../lean/ZetaLogDeriv.lean#L176) · [`landau`](../lean/ZetaLogDeriv.lean#L199) · [`zeta_disc_bound`](../lean/ZetaLogDeriv.lean#L358) · [`zeta_disc_zeros`](../lean/ZetaLogDeriv.lean#L392)
- [`zeta_local`](../lean/ZetaLogDeriv.lean#L433) · [`disc_zero_facts`](../lean/ZetaLogDeriv.lean#L535) · [`zeta_ne_zero_left`](../lean/ZetaLogDeriv.lean#L558) · [`logDeriv_continuousAt`](../lean/ZetaLogDeriv.lean#L569) · [`zeta_logDeriv_left`](../lean/ZetaLogDeriv.lean#L575) · [`exists_far_point`](../lean/ZetaLogDeriv.lean#L639)
- [`heights_arith`](../lean/ZetaLogDeriv.lean#L663) · [`zeta_logDeriv_heights`](../lean/ZetaLogDeriv.lean#L683)

</details>

<details>
<summary>ZetaResidue.lean — 31 declarations</summary>

- [`path_integral`](../lean/ZetaResidue.lean#L24) · [`hasDerivAt_log_sub`](../lean/ZetaResidue.lean#L37) · [`hasDerivAt_log_neg_sub`](../lean/ZetaResidue.lean#L41) · [`log_sub_log_neg_of_im_pos`](../lean/ZetaResidue.lean#L50) · [`log_neg_sub_log_of_im_neg`](../lean/ZetaResidue.lean#L55) · [`rectInt_inv`](../lean/ZetaResidue.lean#L60)
- [`bd_sub_rect`](../lean/ZetaResidue.lean#L115) · [`mem_bd_horiz`](../lean/ZetaResidue.lean#L117) · [`mem_bd_vert`](../lean/ZetaResidue.lean#L128) · [`rectIntegrable_of_continuousOn`](../lean/ZetaResidue.lean#L147) · [`rectInt_congr`](../lean/ZetaResidue.lean#L155) · [`rectInt_add`](../lean/ZetaResidue.lean#L163)
- [`rectInt_const_mul`](../lean/ZetaResidue.lean#L172) · [`RectIntegrable.add`](../lean/ZetaResidue.lean#L178) · [`RectIntegrable.const_mul`](../lean/ZetaResidue.lean#L182) · [`rectInt_sum`](../lean/ZetaResidue.lean#L186) · [`rect_residue`](../lean/ZetaResidue.lean#L214) · [`zetaE_one`](../lean/ZetaResidue.lean#L257)
- [`zetaE_eq`](../lean/ZetaResidue.lean#L259) · [`zetaE_eventuallyEq`](../lean/ZetaResidue.lean#L262) · [`zetaE_analyticAt`](../lean/ZetaResidue.lean#L267) · [`zetaE_eq_zero_iff`](../lean/ZetaResidue.lean#L280) · [`zetaE_order`](../lean/ZetaResidue.lean#L287) · [`weight_eq_dslope`](../lean/ZetaResidue.lean#L298)
- [`weight_differentiable`](../lean/ZetaResidue.lean#L309) · [`phi_differentiable`](../lean/ZetaResidue.lean#L321) · [`dslope_phi_differentiable`](../lean/ZetaResidue.lean#L328) · [`zetaE_order_ne_top`](../lean/ZetaResidue.lean#L333) · [`zetaE_orderNat`](../lean/ZetaResidue.lean#L340) · [`logDeriv_zeta_split`](../lean/ZetaResidue.lean#L351)
- [`zeta_rect`](../lean/ZetaResidue.lean#L380)

</details>

<details>
<summary>ZetaExplicit.lean — 23 declarations</summary>

- [`zeta_ne_zero_right`](../lean/ZetaExplicit.lean#L21) · [`logDeriv_right_bound`](../lean/ZetaExplicit.lean#L25) · [`phi_line`](../lean/ZetaExplicit.lean#L42) · [`norm_exp_line`](../lean/ZetaExplicit.lean#L48) · [`Gt_line_continuous`](../lean/ZetaExplicit.lean#L52) · [`right_integrable`](../lean/ZetaExplicit.lean#L64)
- [`log_div_bound`](../lean/ZetaExplicit.lean#L81) · [`left_integrable`](../lean/ZetaExplicit.lean#L111) · [`weight_strip_bound`](../lean/ZetaExplicit.lean#L144) · [`log_sq_le`](../lean/ZetaExplicit.lean#L179) · [`horiz_tendsto`](../lean/ZetaExplicit.lean#L192) · [`left_pointwise`](../lean/ZetaExplicit.lean#L257)
- [`bracket_integrable`](../lean/ZetaExplicit.lean#L281) · [`left_bound`](../lean/ZetaExplicit.lean#L286) · [`right_line`](../lean/ZetaExplicit.lean#L301) · [`center_re`](../lean/ZetaExplicit.lean#L324) · [`signal_eq`](../lean/ZetaExplicit.lean#L330) · [`signal_summable`](../lean/ZetaExplicit.lean#L336)
- [`signal_continuous`](../lean/ZetaExplicit.lean#L353) · [`rectInt_coords`](../lean/ZetaExplicit.lean#L380) · [`explicit_formula`](../lean/ZetaExplicit.lean#L395) · [`contourData`](../lean/ZetaExplicit.lean#L502) · [`edge_subexp_iff_rh`](../lean/ZetaExplicit.lean#L514)

</details>

<details>
<summary>ZetaHigher.lean — 12 declarations</summary>

- [`theta_le`](../lean/ZetaHigher.lean#L21) · [`theta_le_real`](../lean/ZetaHigher.lean#L33) · [`exp_ge_two`](../lean/ZetaHigher.lean#L44) · [`log_eq`](../lean/ZetaHigher.lean#L55) · [`higher_sum_le`](../lean/ZetaHigher.lean#L61) · [`primeTerm_nonneg`](../lean/ZetaHigher.lean#L141)
- [`term_le`](../lean/ZetaHigher.lean#L151) · [`mul_exp_neg_le`](../lean/ZetaHigher.lean#L190) · [`higher_bound`](../lean/ZetaHigher.lean#L197) · [`higher_continuous`](../lean/ZetaHigher.lean#L250) · [`higher_controlled`](../lean/ZetaHigher.lean#L274) · [`primeOnly_iff_rh`](../lean/ZetaHigher.lean#L280)

</details>

<details>
<summary>ZetaFinal.lean — 4 declarations</summary>

- [`rh_of_edge`](../lean/ZetaFinal.lean#L15) · [`rh_of_primeOnly`](../lean/ZetaFinal.lean#L20) · [`edge_exists_iff_rh`](../lean/ZetaFinal.lean#L25) · [`primeOnly_exists_iff_rh`](../lean/ZetaFinal.lean#L31)

</details>
