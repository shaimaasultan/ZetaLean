import ZetaEdgeCorrelation

/-! The E2 comparison at the actual calibrated width, without projecting the energy. -/
noncomputable section
open Filter
namespace Theorem11.Energy.EdgeCorrelation

def E2 : Prop := ∀ᶠ n : ℕ in atTop, band width n true ≤ band width n false

theorem e2_iff_sign : E2 ↔ ∀ᶠ n : ℕ in atTop, distinct width n ≤ 0 := by
  simp only [E2, band_split, sub_nonpos]

theorem rh_of_e2 (h : E2) : RiemannHypothesis :=
  sign_suffices (e2_iff_sign.mp h)

/-- Normalize the weighted block, retaining its sign. -/
def input (d t : ℝ) := FullPowers.gap d t / (1 - (endRatio d : ℂ))

theorem input_weighted {d : ℝ} (hd : 0 < d) (t : ℝ) :
    let b := (backward d : ℂ)
    let R := FullPowers.residual d
    b^3*R (t+d) + b^2*R (t+2*d) + b*R (t+3*d) + R (t+4*d) =
      -(1-(endRatio d : ℂ))*input d t := by
  have h := FullPowers.weighted hd (t+d)
  dsimp only at h ⊢
  rw [add_sub_cancel_right, show t+d+d=t+2*d by ring,
    show t+d+2*d=t+3*d by ring, show t+d+3*d=t+4*d by ring] at h
  rw [h, input, neg_mul, mul_div_cancel₀ _ (ratio_ne hd)]

/-- The unweighted composition has an interior correction. -/
theorem input_composition {d : ℝ} (hd : 0 < d) :
    FullPowers.residual (4*d) = flank (2*d) (flank d
      (fun t => -(1-(endRatio d : ℂ))*input d (t-d)/4 + FullPowers.inside d t)) := by
  rw [FullPowers.compose hd, FullPowers.unweighted hd]
  congr 2
  funext t
  rw [Pi.add_apply, FullPowers.ends, input, neg_mul, mul_div_cancel₀ _ (ratio_ne hd)]

lemma input_cont (d : ℝ) : Continuous (input d) := by
  have hc := FullPowers.edge_cont d
  unfold input FullPowers.gap
  fun_prop

theorem edge_mix {d : ℝ} (hd : 0 < d) :
    mixV (endRatio d) (FullPowers.edge d) (input d) =
      translateV (4*d) (FullPowers.edge d) := by
  funext t
  rw [mixV, input, mul_div_cancel₀ _ (ratio_ne hd), FullPowers.gap, translateV]
  ring

def diag (d : ℝ) (n : ℕ) := diagMean d d n (cutoff d d n)

def cost (d : ℝ) (n : ℕ) :=
  (1-endRatio d) * (energy d (input d) n -
    endRatio d * energy d (FullPowers.edge d - input d) n)

theorem edge_step {d : ℝ} (hd : 0 < d) (n : ℕ) :
    energy d (FullPowers.edge d) (n+4) =
      endRatio d * energy d (FullPowers.edge d) n + cost d n := by
  have hs : energy d (translateV (4*d) (FullPowers.edge d)) n =
      energy d (FullPowers.edge d) (n+4) := by
    unfold energy
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [translateV]
    rw [show cell d n r + 4*d = cell d (n+4) r by unfold cell; push_cast; ring]
  have h := window_mix d n (FullPowers.edge_cont d) (input_cont d) (endRatio d) 0
  rw [edge_mix hd, mixE, zero_window, zero_window, zero_window, zero_window, hs] at h
  rw [h, cost]
  ring

def slack (d : ℝ) (n : ℕ) :=
  diag d (n+4) - endRatio d * diag d n - cost d n

theorem signed_step {d : ℝ} (hd : 0 < d) (hs : 3*d ≤ Real.log 2) (n : ℕ) :
    distinct d (n+4) = endRatio d * distinct d n - slack d n := by
  have h := edge_step hd n
  rw [edge_energy_split hd hs, edge_energy_split hd hs] at h
  unfold slack diag
  linarith

theorem next_sign (n : ℕ) :
    band width (n+4) true ≤ band width (n+4) false ↔
    endRatio width * distinct width n ≤ slack width n := by
  rw [← sub_nonpos, ← band_split, signed_step width_pos width_small.le, sub_nonpos]

/-- A uniform strict surplus eventually clears any initial positive excess. -/
theorem four_step_sign {C : ℕ → ℝ} {q δ : ℝ} (hq : 0 < q) (hu : q < 1)
    (hp : 0 < δ) (hs : ∀ᶠ n : ℕ in atTop, C (n+4) ≤ q*C n - δ) :
    ∀ᶠ n : ℕ in atTop, C n ≤ 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  let B := ∑ i ∈ Finset.range 4, |C (N+i)|
  obtain ⟨K,hK⟩ := exists_nat_gt (B/δ)
  have hB := (div_lt_iff₀ hp).mp hK
  have h (n : ℕ) (hn : N ≤ n) (hc : 0 < C n) :
      C n + ((n-N)/4 : ℕ) * δ ≤ B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hl : n < N+4
      · have hi : n-N ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
        have hb := Finset.single_le_sum (f := fun i => |C (N+i)|)
          (fun i _ => abs_nonneg _) hi
        dsimp only at hb
        rw [Nat.add_sub_of_le hn] at hb
        rw [show (n-N)/4=0 by omega, Nat.cast_zero, zero_mul, add_zero]
        exact (le_abs_self _).trans hb
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
      have he := hN j (by omega)
      rw [Nat.add_comm 4 j] at hc ⊢
      have hj : 0 < C j := pos_of_mul_pos_right (by linarith : 0 < q*C j) hq.le
      have hi := ih j (by omega) (by omega) hj
      rw [show (j+4-N)/4=(j-N)/4+1 by omega, Nat.cast_add, Nat.cast_one]
      linarith [mul_lt_mul_of_pos_right hu hj]
  refine eventually_atTop.mpr ⟨N+4*K, fun n hn => ?_⟩
  by_contra! hc
  have hk : (K:ℝ) ≤ ((n-N)/4 : ℕ) := by exact_mod_cast (show K ≤ (n-N)/4 by omega)
  linarith [h n (by omega) hc, mul_le_mul_of_nonneg_right hk hp.le]

theorem e2_of_slack {δ : ℝ} (hp : 0 < δ)
    (hs : ∀ᶠ n : ℕ in atTop, δ ≤ slack width n) : E2 := by
  apply e2_iff_sign.mpr
  exact four_step_sign (ratio_range width_pos).1 (ratio_range width_pos).2 hp
    (hs.mono fun n hn => by rw [signed_step width_pos width_small.le]; linarith)

/-- A negative single surplus can be absorbed by the preceding surplus. -/
theorem two_steps (n : ℕ) :
    distinct width (n+8) = (endRatio width)^2 * distinct width n -
      (endRatio width * slack width n + slack width (n+4)) := by
  rw [show n+8=n+4+4 by omega, signed_step width_pos width_small.le,
    signed_step width_pos width_small.le]
  ring

/-- If the diagonal increment diverges, the strict surplus test loses no generality. -/
theorem slack_iff_of_increment
    (hg : Tendsto (fun n => diag width (n+4) - endRatio width * diag width n) atTop atTop) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, δ ≤ slack width n) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨δ,hδ,h⟩
    exact rh_of_e2 (e2_of_slack hδ h)
  · intro rh
    have D := Explicit.contourData width_pos
    have hs := (rh_iff_energy D.width D.strip D.mult D.mass).mp rh
    have hc := control_add D.tail hs
    rw [sub_add_cancel] at hc
    have hv : Controlled width (FullPowers.edge width) := by
      rw [FullPowers.edge_discrepancy]
      exact v_control hc
    obtain ⟨_,B,_,hb⟩ := hv
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hg.eventually (eventually_ge_atTop (B+1))] with n hn
    change B+1 ≤ diag width (n+4) - endRatio width * diag width n at hn
    have h := hb (n+4)
    rw [edge_step width_pos] at h
    unfold slack
    linarith [mul_nonneg (ratio_range width_pos).1.le
      (energy_nonneg width (FullPowers.edge width) n)]

/-- Two consecutive weighted blocks can compensate for a negative single surplus. -/
theorem e2_of_two_steps {δ : ℝ} (hp : 0 < δ)
    (hs : ∀ᶠ n : ℕ in atTop, δ ≤ endRatio width * slack width n + slack width (n+4)) :
    E2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  obtain ⟨hq,hu⟩ := ratio_range width_pos
  have h (r : ℕ) : ∀ᶠ k : ℕ in atTop, distinct width (2*k+r) ≤ 0 := by
    apply four_step_sign (q := endRatio width ^ 2) (by positivity) (by nlinarith) hp
    refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    rw [show 2*(k+4)+r=2*k+r+8 by omega, two_steps]
    exact sub_le_sub_left (hN (2*k+r) (by omega)) _
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((h 0).and (h 1))
  apply e2_iff_sign.mpr
  refine eventually_atTop.mpr ⟨2*M, fun n hn => ?_⟩
  obtain ⟨he,ho⟩ := hM (n/2) (by omega)
  rcases (show n = 2*(n/2)+0 ∨ n = 2*(n/2)+1 by omega) with h | h
  · rw [← h] at he
    exact he
  · rw [← h] at ho
    exact ho

/-- Conversely, the strict one-step condition implies the two-step condition. -/
theorem paired_of_single {δ : ℝ} (hp : 0 < δ)
    (hs : ∀ᶠ n : ℕ in atTop, δ ≤ slack width n) :
    ∀ᶠ n : ℕ in atTop, δ ≤ endRatio width * slack width n + slack width (n+4) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  exact (hN (n+4) (by omega)).trans (le_add_of_nonneg_left
    (mul_nonneg (ratio_range width_pos).1.le (hp.le.trans (hN n hn))))

theorem paired_iff_of_increment
    (hg : Tendsto (fun n => diag width (n+4) - endRatio width * diag width n) atTop atTop) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      δ ≤ endRatio width * slack width n + slack width (n+4)) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨δ,hδ,h⟩
    exact rh_of_e2 (e2_of_two_steps hδ h)
  · intro rh
    obtain ⟨δ,hδ,h⟩ := (slack_iff_of_increment hg).mpr rh
    exact ⟨δ,hδ,paired_of_single hδ h⟩

/- Constant comparison channels test only the geometric implication. -/
def flatV (d : ℝ) (_ : ℝ) : ℂ := (forward d : ℂ) - 1
def flatR (d : ℝ) (_ : ℝ) : ℂ := 2 - middle d

theorem flat_reciprocal (d t : ℝ) :
    flatR d t = (backward d : ℂ) * flatV d (t-d) - flatV d t := by
  have h : (forward d : ℂ) * backward d = 1 := by
    exact_mod_cast (reciprocal_weights d).1
  unfold flatR flatV
  rw [(reciprocal_weights d).2]
  linear_combination -h

theorem flat_step (d : ℝ) : flatR (2*d) = flank d (adjacent d (flatR d)) := by
  funext t
  unfold flank adjacent flatR
  rw [double_middle]
  ring

theorem flat_composition (d : ℝ) :
    flatR (4*d) = flank (2*d) (flank d (blockFour d (flatR d))) := by
  rw [show 4*d = 2*(2*d) by ring, flat_step, flat_step d, adjacent_flank]
  rfl

/-- The ordered cross term of two identical unit-density channels is positive on every cell. -/
theorem flat_cross_positive {d : ℝ} (hd : 0 < d) (n : ℕ) :
    0 < energy d (flatV d + flatV d) n - 2 * energy d (flatV d) n := by
  have hp : 1 < forward d := Real.one_lt_exp_iff.mpr (by positivity)
  have hn : (forward d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne')
  simp only [energy, Pi.add_apply, flatV, ← two_mul, norm_mul, Complex.norm_ofNat,
    intervalIntegral.integral_const, sub_zero, one_smul]
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hn)]

#print axioms e2_iff_sign
#print axioms rh_of_e2
#print axioms input_weighted
#print axioms input_composition
#print axioms input_cont
#print axioms edge_mix
#print axioms edge_step
#print axioms signed_step
#print axioms next_sign
#print axioms four_step_sign
#print axioms e2_of_slack
#print axioms two_steps
#print axioms slack_iff_of_increment
#print axioms e2_of_two_steps
#print axioms paired_of_single
#print axioms paired_iff_of_increment
#print axioms flat_reciprocal
#print axioms flat_step
#print axioms flat_composition
#print axioms flat_cross_positive
end Theorem11.Energy.EdgeCorrelation
