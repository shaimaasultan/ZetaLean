import ZetaEdgeFold
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The wide edge test. Powers of the same prime may overlap. -/
noncomputable section
open Filter Finset MeasureTheory
namespace Theorem11.Energy.EdgeCorrelation.Wide

def h := Real.pi / 2

theorem pos : 0 < h := by unfold h; positivity

theorem ratio : endRatio h = Real.exp (-Real.pi) := by
  rw [endpoint_ratio, h]
  congr 1
  ring

theorem calibration : gammaWidth (height (1/(2*Real.pi))) = h := by
  have ha : 1/(2*Real.pi) ∈ Set.Ioo (0:ℝ) Real.pi := by
    constructor
    · positivity
    · apply (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
      nlinarith [Real.pi_gt_three]
  rw [gamma_width ha, h]
  field_simp
  ring

theorem overlap_range : Real.log 2 < 3*h ∧ 3*h < 7*Real.log 2 := by
  unfold h
  constructor
  · linarith [Real.pi_gt_three, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · linarith [Real.pi_lt_d2, Real.log_two_gt_d9]

def active (s : Finset ℕ) (t : ℝ) (i : ℕ) :=
  s.filter (fun j => i.minFac = j.minFac ∧ term h i t ≠ 0 ∧ term h j t ≠ 0)

lemma active_card (s : Finset ℕ) (t : ℝ) (i : ℕ) : (active s t i).card ≤ 7 := by
  suffices (active s t i).card ≤ (range 7).card by simpa using this
  apply card_le_card_of_injOn (fun j => j.factorization j.minFac % 7)
  · intro j _
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  intro j hj k hk he
  obtain ⟨_,ej,_,hj'⟩ := mem_filter.mp hj
  obtain ⟨_,ek,_,hk'⟩ := mem_filter.mp hk
  have e := ej.symm.trans ek
  have pj := (term_support hj').1
  have pk := (term_support hk').1
  have hl : Real.log 2 ≤ Real.log k.minFac := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (Nat.minFac_prime pk.ne_one).two_le
  have hg := (pair_support (mul_ne_zero hj' hk')).trans
    (overlap_range.2.trans_le (mul_le_mul_of_nonneg_left hl (by norm_num)))
  rw [Higher.log_eq pj, Higher.log_eq pk, e] at hg
  obtain ⟨a,b⟩ := abs_lt.mp hg
  change j.factorization j.minFac % 7 = k.factorization k.minFac % 7 at he
  rw [e] at he
  have hn : j.factorization k.minFac = k.factorization k.minFac := by
    have hn := Real.log_natCast_nonneg k.minFac
    by_contra ne
    rcases (show j.factorization k.minFac + 7 ≤ k.factorization k.minFac ∨
        k.factorization k.minFac + 7 ≤ j.factorization k.minFac by omega) with u | u
    · have hu : (j.factorization k.minFac : ℝ)+7 ≤ k.factorization k.minFac := by exact_mod_cast u
      linarith [mul_le_mul_of_nonneg_right hu hn]
    · have hu : (k.factorization k.minFac : ℝ)+7 ≤ j.factorization k.minFac := by exact_mod_cast u
      linarith [mul_le_mul_of_nonneg_right hu hn]
  have hx := pj.minFac_pow_factorization_eq
  rw [e, hn, pk.minFac_pow_factorization_eq] at hx
  exact hx.symm

def sameAt (s : Finset ℕ) (t : ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, if i.minFac = j.minFac then term h i t * term h j t else 0

theorem same_bound (s : Finset ℕ) (t : ℝ) :
    |sameAt s t| ≤ 7 * diagonal s (fun i => term h i t) := by
  have hin (j : ℕ) (_ : j ∈ s) : (s.filter fun i => j ∈ active s t i).card ≤ 7 := by
    apply le_trans _ (active_card s t j)
    apply card_le_card
    intro i hi
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    obtain ⟨_,he,a,b⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hi,he.symm,b,a⟩
  have hb := sparse_pairs s (fun i => term h i t) (active s t) 7
    (fun i _ => active_card s t i) hin (fun _ _ => filter_subset _ _)
  norm_num only [Nat.cast_ofNat] at hb
  refine le_trans ?_ hb
  unfold sameAt
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [active, sum_filter]
  apply sum_le_sum
  intro j _
  by_cases a : term h i t = 0
  · simp [a]
  by_cases b : term h j t = 0
  · simp [b]
  by_cases e : i.minFac = j.minFac <;> simp [e,a,b]

def groupEnergy (n : ℕ) :=
  ∫ r in (0:ℝ)..1, sameAt (range (cutoff h h n)) (cell h n r)

lemma same_cont (n : ℕ) (s : Finset ℕ) :
    Continuous (fun r => sameAt s (cell h n r)) := by
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  by_cases e : i.minFac = j.minFac
  · simp only [if_pos e]
    exact (term_cont h h n i).mul (term_cont h h n j)
  · simp [e, continuous_const]

theorem group_bound (n : ℕ) : |groupEnergy n| ≤ 7 * diag h n := by
  let s := range (cutoff h h n)
  have hc := same_cont n s
  have hg : Continuous (fun r => diagonal s (cellTerm h h n r)) :=
    continuous_finset_sum _ (fun i _ => (term_cont h h n i).pow 2)
  unfold groupEnergy diag diagMean
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  exact intervalIntegral.integral_mono_on zero_le_one (hc.abs.intervalIntegrable _ _)
    ((continuous_const.mul hg).intervalIntegrable _ _) (fun r _ => same_bound s (cell h n r))

theorem wide_split (n : ℕ) :
    energy h (FullPowers.edge h) n = groupEnergy n + distinct h n := by
  let s := range (cutoff h h n)
  have hc := term_cont h h n
  let f := fun (r : ℝ) (i j : ℕ) =>
    if i.minFac = j.minFac then (0:ℝ) else cellTerm h h n r i * cellTerm h h n r j
  have hf (i j : ℕ) : Continuous (fun r => f r i j) := by
    by_cases he : i.minFac = j.minFac
    · simp [f, he, continuous_const]
    · simp only [f, if_neg he]
      exact (hc i).mul (hc j)
  have hi (i : ℕ) : Continuous (fun r => ∑ j ∈ s, f r i j) :=
    continuous_finset_sum _ (fun j _ => hf i j)
  have hd : distinct h n = ∫ r in (0:ℝ)..1, ∑ i ∈ s, ∑ j ∈ s, f r i j := by
    rw [intervalIntegral.integral_finset_sum (fun i _ => (hi i).intervalIntegrable _ _)]
    apply sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finset_sum (fun j _ => (hf i j).intervalIntegrable _ _)]
    apply sum_congr rfl
    intro j _
    by_cases he : i.minFac = j.minFac <;> simp [he, f, pair]
  rw [hd, groupEnergy, ← intervalIntegral.integral_add ((same_cont n s).intervalIntegrable _ _)
    ((continuous_finset_sum s (fun i _ => hi i)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le zero_le_one] at hr
  have ht : cell h n r ≤ cell h n 1 :=
    mul_le_mul_of_nonneg_left (add_le_add_left hr.2 _) pos.le
  dsimp only
  rw [edge_finite pos ((Real.exp_le_exp.mpr (add_le_add_right ht (2*h))).trans_lt
      (cutoff_gt h h n)), Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two, sum_mul,
      sameAt, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases he : i.minFac = j.minFac <;> simp [he, f, cellTerm]

theorem group_subexp : UpperSubexp h (fun n => |groupEnergy n|) := by
  intro ε he
  obtain ⟨B,hB,hb⟩ := diagonal_subexp pos pos ε he
  refine ⟨7*B, by positivity, ?_⟩
  filter_upwards [hb] with n hn
  rw [mul_assoc]
  exact (group_bound n).trans (mul_le_mul_of_nonneg_left hn (by norm_num))

theorem distinct_iff_rh : UpperSubexp h (distinct h) ↔ RiemannHypothesis := by
  rw [← Explicit.edge_subexp_iff_rh pos]
  constructor
  · intro hc ε he
    obtain ⟨B,hB,hb⟩ := group_subexp ε he
    obtain ⟨C,hC,hc'⟩ := hc ε he
    refine ⟨B+C,add_nonneg hB hC,?_⟩
    filter_upwards [hb,hc'] with n hn hcn
    rw [wide_split,add_mul]
    exact add_le_add ((le_abs_self _).trans hn) hcn
  · intro hc ε he
    obtain ⟨B,hB,hb⟩ := group_subexp ε he
    obtain ⟨C,hC,hc'⟩ := hc ε he
    refine ⟨B+C,add_nonneg hB hC,?_⟩
    filter_upwards [hb,hc'] with n hn hcn
    rw [wide_split] at hcn
    rw [add_mul]
    linarith [neg_le_abs (groupEnergy n)]

def WideE2 := ∀ᶠ n : ℕ in atTop, band h n true ≤ band h n false

theorem wide_sign : WideE2 ↔ ∀ᶠ n : ℕ in atTop, distinct h n ≤ 0 := by
  simp only [WideE2, band_split, sub_nonpos]

theorem rh_of_wide (hs : WideE2) : RiemannHypothesis := by
  apply distinct_iff_rh.mp
  intro ε _
  exact ⟨0,le_rfl,by simpa only [zero_mul] using wide_sign.mp hs⟩

def surplus (n : ℕ) := groupEnergy (n+4) - endRatio h * groupEnergy n - cost h n

theorem wide_step (n : ℕ) :
    distinct h (n+4) = endRatio h * distinct h n - surplus n := by
  have he := edge_step pos n
  rw [wide_split,wide_split] at he
  unfold surplus
  linarith

theorem wide_pair (n : ℕ) :
    distinct h (n+8) = (endRatio h)^2 * distinct h n -
      (endRatio h * surplus n + surplus (n+4)) := by
  rw [show n+8=n+4+4 by omega, wide_step, wide_step n]
  ring

theorem wide_of_surplus {δ : ℝ} (hp : 0 < δ)
    (hs : ∀ᶠ n : ℕ in atTop, δ ≤ surplus n) : WideE2 := by
  apply wide_sign.mpr
  exact four_step_sign (ratio_range pos).1 (ratio_range pos).2 hp
    (hs.mono fun n hn => by rw [wide_step]; linarith)

theorem wide_of_pair {δ : ℝ} (hp : 0 < δ)
    (hs : ∀ᶠ n : ℕ in atTop, δ ≤ endRatio h * surplus n + surplus (n+4)) :
    WideE2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  obtain ⟨hq,hu⟩ := ratio_range pos
  have hpar (r : ℕ) : ∀ᶠ k : ℕ in atTop, distinct h (2*k+r) ≤ 0 := by
    apply four_step_sign (q := endRatio h ^ 2) (by positivity) (by nlinarith) hp
    refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    rw [show 2*(k+4)+r=2*k+r+8 by omega, wide_pair]
    exact sub_le_sub_left (hN (2*k+r) (by omega)) _
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((hpar 0).and (hpar 1))
  apply wide_sign.mpr
  refine eventually_atTop.mpr ⟨2*M, fun n hn => ?_⟩
  obtain ⟨he,ho⟩ := hM (n/2) (by omega)
  rcases (show n = 2*(n/2)+0 ∨ n = 2*(n/2)+1 by omega) with h | h
  · rw [← h] at he
    exact he
  · rw [← h] at ho
    exact ho


#print axioms pos
#print axioms ratio
#print axioms calibration
#print axioms overlap_range
#print axioms active_card
#print axioms same_bound
#print axioms same_cont
#print axioms group_bound
#print axioms wide_split
#print axioms group_subexp
#print axioms distinct_iff_rh
#print axioms wide_sign
#print axioms rh_of_wide
#print axioms wide_step
#print axioms wide_pair
#print axioms wide_of_surplus
#print axioms wide_of_pair
end Theorem11.Energy.EdgeCorrelation.Wide
