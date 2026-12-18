# Proof plan for Shaimaa Said Soltan’s kernel–lattice criterion

**Transfer inside the strip.** [MirrorStrip.md](MirrorStrip.md) uses the fifth power of the Gaussian cotangent cell on prime-power phases. The original zeta argument is zero-free within $1/(19\log |t|)$ of either strip edge for $|t|\ge5$. Extending this to the full half-unit remains open.

**Scope of earlier all-height exclusions.** [midpoint_lock and lock_range](../lean/ZetaLean.lean#L233) exclude off-midpoint zeros of the cotangent kernel for every $|t|\ge2$. [clean_center](../lean/ShiftTest.lean#L100) excludes zeros of the corrected transform at $1+it$ for every real $t$. [both_shifts](../lean/ShiftTest.lean#L53) treats the arguments $1/2-s$ and $s/2-1$. For the original argument, [balance_to_lock_iff](../lean/ZetaLean.lean#L269) identifies the missing implication from eta balance to the kernel equation. [gamma_from_horizontal_count](../lean/GaussianBands.lean#L10) takes horizontal uniqueness as a hypothesis.

**Distinct odd products.** [CollectivePhase.md](CollectivePhase.md) gives a lower bound for the primitive limit simultaneously for all displacements at least $\delta$ outside $O(T^{1-4\delta^2}\log^7 T)$ unit intervals in $[T,2T]$. The exceptional intervals remain unresolved.

**Collective alternating sum.** [DyadicMirror.md](DyadicMirror.md) sums all powers of two for each primitive odd product in the adaptive two-shift test. The resulting common factor has height-independent magnitude. A cumulative cotangent cutoff gives a convergent test across odd products. Its nonzero limit remains open.

**Odd–even rectangles.** [RectangleLock.md](RectangleLock.md) derives an exact two-shift inversion of the cotangent weight. Removing common divisors preserves the zero condition at nonzero heights. The adaptive scale restores positivity within each raw product group, but the alternating coefficients already differ in sign at prime norms 5 and 17. Excluding the two-shift cancellation at every height remains open.

**Gaussian integral and gamma reality.** [GaussianBands.md](GaussianBands.md) proves the implication for $|\Im s|\le26.5$ by a bounded contour calculation. All positive integer powers of the mirror cell share the same alternating factor at arbitrary heights.

**Direct Gaussian representation.** [GaussianGamma.md](GaussianGamma.md) expresses both gamma products and the corrected alternating transform as moments of the same fourth angular harmonic. The equality at actual zeros remains open.

**Center line and cutoff limit.** [CenterLine.md](CenterLine.md) rules out a bound uniform over all intermediate mirror cutoffs by a sign change across 1. A bound at the single moving cutoff $y=X^2$ is sufficient and open.

**Gaussian mirror inverse.** [MirrorInverse.md](MirrorInverse.md) proves square-root cancellation for the primitive odd lattice average and a bound with corrected signs at split primes through $(\log X)^2$. The large split-prime parity remainder is open.

**Transfer to the half-shift.** [HalfTransfer.md](HalfTransfer.md) gives the exact inverse by Möbius summation, verifies which residues survive, and obtains a shrinking zero-free radius at every height. The fixed half-unit target remains open.

**Prime mirror.** [PrimeMirror.md](PrimeMirror.md) separates the two classes modulo four and proves a collective estimate for the reflected kernel. That kernel removes the poles. The estimate for the detecting half-shift remains open.

**Gaussian prime angles.** [GaussianFold.md](GaussianFold.md) evaluates the signed angular defect on the cotangent lattice and separates the analytic corrections from the first prime sum. The remaining radius estimate is open.

**Argument shifts.** [ShiftTest.md](ShiftTest.md) tests the proposed shifts, removes artificial alternating zeros by a cotangent correction and derives a positive local exclusion radius at every height. The half-unit radius remains open.

**Arbitrary heights.** [OddAlignment.md](OddAlignment.md) excludes shared zeros below height 7.5 off the midpoint and proves that at larger heights either complex channel vanishes precisely when both vanish. Shared nonvanishing at high heights is open.

**Alternating cancellation in a bounded band.** [AlternatingLock.md](AlternatingLock.md) proves exact balance for the unique zero at heights 14.115–14.155 using both reflected transforms and a uniform interval check. A fixed real projection cannot keep that sign for all heights.

**Half-argument gamma balance.** [GammaLock.md](GammaLock.md) calculates the alternating cotangent tail at actual zeta zeros. The relative error is exponentially small in height. Exact equality remains open.

**Figure 1 and the extra half-shift.** [FoldShift.md](FoldShift.md) derives the gamma-free zeta ratio, recovers the fold, and shows why preserving all the reflection ratios still permits a positive increment.

**Folded slope integral.** [FoldSlope.md](FoldSlope.md) bounds the full kernel-weighted integral unconditionally and identifies its logarithmic coefficient as a sum of squares of folded midpoint residues. Proving this coefficient vanishes remains open.

**Folding papers.** [FoldBridge.md](FoldBridge.md) connects the sine–cosine gap to both residues and isolates the possible negative contributions to the horizontal well. The local integral bound remains open.

**Midpoint and first node.** [TwoResidues.md](TwoResidues.md) gives exact phase and amplitude tests for each pole of the centered construction. [TwoResidues.lean](../lean/TwoResidues.lean) treats the two residue limits at the same pole. The written density-one amplitude bound permits exceptions. The phase equality away from resonant heights and the amplitude bound at resonant heights are still open. Together they would suffice for RH.

**Centered waves.** [CenteredWave.md](CenteredWave.md) separates the single traveling wave from the standing wave. The single wave fails at the first pair. [Lean](../lean/CenteredWave.lean) proves the standing-wave remainder has zero odd projection. This is built into the synthesis even for off-line zeros, so it cannot supply detection in Theorem 7.

**Even-weight test.** [EvenWeight.md](EvenWeight.md) tests the profile itself on the same grid. The odd spectral product leaves a hyperbolic sine after the original exponential is included. The first reflected pair fails in both components. [Lean](../lean/EvenWeight.lean) checks the parity, residues, pairing and the sign deduction given the integral bounds.

**Companion-to-remainder test.** [FirstPair.md](FirstPair.md) gives the exact projection integral and a written counterexample at the first reflected pair for the cotangent-phase choice $a=r=1/8$. Both the real and imaginary projections fail there. [FirstPair.lean](../lean/FirstPair.lean) verifies the integral identity and the scalar inequalities used in the proof.

**Cotangent normalization without quartic damping.** [CotangentPhase.md](CotangentPhase.md) derives the odd signal and tests a logarithmic derivative rule. [Lean](../lean/CotangentPhase.lean) verifies exact input cancellation on the centered grid and nonzero spectral residues. The written contour argument establishes failure of the full complex remainder lock for that rule. Quartic damping alone does not explain the failure.

**Fixed-lattice update.** The [discrete proof](DiscreteLock.md) finds arbitrarily large failed nodes for the corrected K2 tail even when the offset is fixed. [Lean](../lean/DiscreteLock.lean) verifies the finite test and the implication from the two limiting estimates. The contour estimates are written mathematics. This rules out the proposed unconditional lock for this kernel. It leaves the question for other normalizations separate.

**K1 and K2 update.** [Written results and limits](K1_K2.md) and [Lean proofs](../lean/PaperKernel.lean) supersede the initial status below for the paired lock and spectral quotient. The corrected transform preserves nonzero residues but cannot reproduce the midpoint-even input on an interval. Check the distinction between a single offset and all offsets before attempting detection.

The primary reference is the [62-page journal paper](file:///C:/Zeta_Functional_Theta/FinalVersion-JMR-V18N2.pdf). Page numbers below are PDF pages. The [148-page manuscript](A%20Kernel%E2%80%93Lattice%20Criterion%20Equivalent%20to%20the%20Riemann%20Hypothesis2.pdf) has different numbering and a separate Appendix A. The goal is to prove the paper’s own symmetry claim. This plan excludes the prime-energy programme.

## What would finish the argument?

Keep three statements separate.

1. **Midpoint uniqueness.** A particular real kernel equation has only the midpoint solution in its admissible window.
2. **Detection.** The actual zeta remainder has zero odd projection on the specified samples if and only if RH holds (journal Theorem 7, p. 29).
3. **Unconditional locking.** Derive that vanishing from the construction without assuming RH. For the direct cotangent proof, derive the lock equation at the real part of every nontrivial zero.

The first statement is proved in a restricted range. Neither the second nor the third follows just from symmetry. An equivalence paper can end at statement 2. A proof of RH requires the reverse implication in 2 and statement 3, or a direct proof of the lock at every zero.

## Audit of the proof chain

| Journal claim | Established result | Outstanding work |
|---|---|---|
| Theorem 11, pp. 37–38 | [Unique principal inverse](../lean/ZetaLean.lean#L79) for every positive height. | No missing positive heights. The inverse also exists at heights with no zero. |
| Theorems 10 and 15, pp. 35, 44 | [Midpoint uniqueness](../lean/ZetaLean.lean#L233) for $0<a\le\pi/2$, $0<x<1$. The principal parameter is in this range for $|t|\ge2$. | Restrict the printed claim or use the paired correction below. |
| Zero selection and coverage | [Critical-line criterion](../lean/ZetaLean.lean#L132), [coverage equivalence](../lean/ZetaLean.lean#L148) and [strip balance](../lean/ZetaLean.lean#L182). | Prove coverage. The Lean balance uses $(1-2^{1-s})\zeta(s)$. Identifying it with a separately constructed remainder requires a proof. |
| Theorems 4–6, pp. 24–28 | [Exact odd cancellation condition](../lean/ZetaLean.lean#L1186) for specified terms. [Origin parity counterexample](../lean/ZetaLean.lean#L756). | Construct the actual transform with convergent contours, correct residues and the required midpoint parity. The triangular weight in ZetaExplicit.lean is different. |
| Theorems 7–9, pp. 29–35 | [Conditional sampling results](../lean/ZetaLean.lean#L1261) and [dense refinement](../lean/ZetaLean.lean#L1363) for continuous odd projection. | Prove both directions for one precisely quantified lattice. A single-mode calculation cannot exclude cancellation in the whole sum. |
| Theorems 12–14, pp. 38–43 | [Harmonic evaluations](../lean/ZetaLean.lean#L376), [reflected lock](../lean/ZetaLean.lean#L397), [counterexample to cancellation implying odd vanishing](../lean/ZetaLean.lean#L452). | Derive the harmonic hypothesis for the same remainder. Check [joint rigidity](../lean/ZetaLean.lean#L1298) before imposing it globally. |
| Theorem 16, pp. 53–55 | A constant cotangent product is elementary at the stated phase. | Correct its value and prove the connection to the actual tail. |
| Theorem 17, p. 58 | Density of sampled heights would establish approximation. | Approximation does not give exact zero selection or exclude off-line zeros. Keep this separate from the proof. |

## Corrections before using the printed statements

### 1. An exact extra root and a paired repair

Set $A=\cot(ax)$, $B=\cot(a(1-x))$, $q=\sqrt{AB}$. The printed equation factors as

$$\Phi(a,x)=(q-A)(q+A-1).$$

Choose $u=\arctan 3$, $v=\arctan(3/4)$, $a=u+v$, $x=u/a$.
Then $0<x<1$, $x\ne1/2$, $\pi/2<a<\pi$ and
$(A,B,q)=(1/3,4/3,2/3)$. The second factor vanishes. This disproves the unrestricted uniqueness claim even with a real positive radicand.

**[Paired version, verified in Lean](../lean/PaperKernel.lean#L30).** For $0<a<\pi$, $0<x<1$ and $AB>0$,

$$\Phi(a,x)=\Phi(a,1-x)=0\quad\Longleftrightarrow\quad x=1/2.$$

If $AB>0$, both cotangents are positive since both angles cannot exceed $\pi/2$. If $q=A$ or $q=B$, squaring gives $A=B$. Otherwise both second factors vanish, giving $q+A=q+B=1$, again $A=B$. Strict decrease of cotangent on $(0,\pi)$ gives the midpoint. At the excluded boundary $AB=0$, the other cotangent is positive and must equal 1 for both equations to hold. This yields an exception at $a=3\pi/4$, $x=1/3$ or $2/3$. The strict product condition excludes both exceptions. At the midpoint both equations hold directly.

This repair is algebraic. It does not supply either equation at a zeta zero. In the already proved range a single equation suffices.

### 2. Lemma 24 on page 31 cannot hold with Schwartz decay

Fix $a>0$ and any fixed offset $r$. At $x_n=(n+r)/(2a)$ the product is
$D_a(x_n)=\cot((n+r)/2)\cot(a-(n+r)/2)$.
Choose a closed interval of phases modulo $\pi$ with nonempty interior avoiding both poles. The phases visit it infinitely often by irrational rotation, since $1/(2\pi)$ is irrational. On that subsequence $D_a$ is bounded. Thus $N_a(x_n)\to0$ forces $D_a(x_n)N_a(x_n)\to0$ along the subsequence, contradicting constant $-1/2$. Even decay to zero alone is too strong. The same argument applies to $n/a$ with phase step 1.

On p. 54, $\cos a=0$ gives $\cos(ax)\cos(a(1-x))=\sin(ax)\sin(a(1-x))$. The bare product is **1** wherever defined. A constant multiplier $-1/2$ restores the sample value after removable extension but makes the entire spatial kernel constant. That loses the intended spatial variation. Neither alteration establishes the transform.

### 3. Reflection and residues

Use $u=x-1/2$ and project by $[f(1/2+u)-f(1/2-u)]/2$. Reflections about 0, $1/2$ and $-1/2$ differ. In particular p. 30 uses $x\mapsto -x-1$. Supply the coordinate change before identifying that companion with the projection on p. 29.

The 148-page draft, p. 51, defines the spectral weight by $\widehat A_a/(\xi'/\xi)$. At a zero of multiplicity $m$, the denominator has principal part $m/(s-\rho)$. If the numerator is regular there, the quotient vanishes and the product has no pole. Nonzero residue interpolation cannot then be imposed independently. Also $|e^{isx}|=e^{-x\Im s}$ grows in one vertical direction for $x\ne0$. Give an actual convergence estimate before shifting contours. See [XiCancellation.md](XiCancellation.md).

### 4. Harmonic cancellation is weaker than vanishing

For $E(u)=A\cos(\lambda u)$ and $O(u)=B\sin(\lambda u)$, H3 gives
$(A/\lambda-B)\sin(\lambda s/2)=0$. This fixes $B=A/\lambda$ on a nondegenerate window. It allows a nonzero odd part. See [IntegralLink.md](IntegralLink.md). A proof needs an independent condition on the actual remainder.

## Order of work

1. **Keep the proved midpoint range.** Use $a=\Gamma^{-1}(|t|)$ for $|t|\ge2$. Handle $|t|<2$ separately. [ThetaWell.md](ThetaWell.md) contains a written low-height estimate whose analytic inputs still need verification for a Lean proof. The paired extension is optional.
2. **Derive the actual remainder.** Fix one offset convention and a single midpoint projection. Resolve Lemma 24 first. If preserving the original cotangent product, give up the incompatible combination of constant nonzero calibration and decaying normalization. Label any revised criterion explicitly. Verify nonzero spectral weights, convergence, multiplicities and every contour term. Stop if the construction cancels its own zero residues.
3. **Prove detection in two directions.** Under RH compute the paired contributions at the reflected arguments and prove odd vanishing. Conversely, prove that a noncentral zero forces nonvanishing of the complete projected sum at some allowed sample. Check the quartet $\rho,\bar\rho,1-\rho,1-\bar\rho$ before attempting the infinite sum. If every offset is used, state that this covers the entire real line. A proof for every offset cannot silently be used for one fixed offset.
4. **Prove the missing implication independently.** For $s=x+it$ in the open strip with $|t|\ge2$, derive

   $$\Re\eta_D(s)=\Im\eta_D(s)=0\ \Longrightarrow\ \Phi(\Gamma^{-1}(|t|),x)=0,\qquad \eta_D(s)=(1-2^{1-s})\zeta(s).$$

   The symbol $\eta_D$ is distinct from the contour remainder $\eta_a$. [balance_to_lock_iff](../lean/ZetaLean.lean#L269) proves this is exactly the pointwise RH implication. A useful intermediate result would be an independently derived identity expressing the lock in terms of the two balances with coefficients regular at their common zeros. Division by the balance or by zeta at a zero cannot establish it. If the remainder route is used, prove its odd vanishing without assuming RH and invoke step 3.

## Appendix A in the longer manuscript only

Page 136 gives different formulas for $P$ and $H$. With the A.2 definitions, $Z=H\zeta+sP$. For $H\ne0$ and $s\ne0$, $Z=0$ gives $\zeta=-sP/H$, which is **nonzero** when $P\ne0$. Theorem 30 on p. 139 needs the missing compatibility condition. Theorem 31 on p. 140 uses $\zeta(s)=0$ in the proof. Also $S=1/2$ and $P=0$ would require $a^2/n-a=0$, impossible for $0<a<1$ and nonzero integer $n$. If $S$ is a different coordinate from $\Re s$, derive their relation first. Do not use this appendix to close the journal argument.
