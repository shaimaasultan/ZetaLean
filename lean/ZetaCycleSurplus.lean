import ZetaWideFold

/-! Full-cycle surplus and the contribution of repeated prime bases. -/
noncomputable section
open Filter Finset MeasureTheory
namespace Theorem11.Energy.EdgeCorrelation.Wide

theorem full_cycle : 4*h = 2*Real.pi := by unfold h; ring

def paired (n : ℕ) := endRatio h * surplus n + surplus (n+4)
def PositivePairs := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, δ ≤ paired n

theorem paired_rh (hp : PositivePairs) : RiemannHypothesis := by
  obtain ⟨δ,hδ,hs⟩ := hp
  exact rh_of_wide (wide_of_pair hδ hs)

def increment (f : ℕ → ℝ) (n : ℕ) := f (n+8) - (endRatio h)^2 * f n

theorem paired_identity (n : ℕ) :
    paired n = increment groupEnergy n - increment (energy h (FullPowers.edge h)) n := by
  unfold increment paired
  rw [wide_split,wide_split,wide_pair]
  ring

theorem shared_base_small {i j : ℕ} {t : ℝ} (hne : i ≠ j)
    (he : i.minFac = j.minFac) (hp : term h i t * term h j t ≠ 0) :
    Real.log i.minFac < 3*h := by
  have hi := (term_support (left_ne_zero_of_mul hp)).1
  have hj := (term_support (right_ne_zero_of_mul hp)).1
  have hg := abs_lt.mp (pair_support hp)
  rw [Higher.log_eq hi, Higher.log_eq hj, he] at hg
  rw [he]
  have hn : i.factorization j.minFac ≠ j.factorization j.minFac := by
    intro hh
    have hx := hi.minFac_pow_factorization_eq
    rw [he, hh, hj.minFac_pow_factorization_eq] at hx
    exact hne hx.symm
  have hpos := Real.log_natCast_nonneg j.minFac
  rcases lt_or_gt_of_ne hn with hu | hu
  · have hh : (i.factorization j.minFac : ℝ)+1 ≤ j.factorization j.minFac := by exact_mod_cast hu
    linarith [mul_le_mul_of_nonneg_right hh hpos]
  · have hh : (j.factorization j.minFac : ℝ)+1 ≤ i.factorization j.minFac := by exact_mod_cast hu
    linarith [mul_le_mul_of_nonneg_right hh hpos]

def small (s : Finset ℕ) (t : ℝ) :=
  s.filter fun i => term h i t ≠ 0 ∧ Real.log i.minFac < 3*h

def bases := ⌊Real.exp (3*h)⌋₊ + 1

theorem small_card (s : Finset ℕ) (t : ℝ) : (small s t).card ≤ bases*7 := by
  have hm : ∀ i ∈ small s t, i.minFac ∈ range bases := by
    intro i hi
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hi
    have hx := (term_support ha).1
    have hp : 0 < (i.minFac : ℝ) := by exact_mod_cast (Nat.minFac_prime hx.ne_one).pos
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((Real.log_lt_iff_lt_exp hp).mp hb).le))
  have hc (p : ℕ) : ((small s t).filter fun i => i.minFac = p).card ≤ 7 := by
    by_cases he : ((small s t).filter fun i => i.minFac = p).Nonempty
    · obtain ⟨i,hi⟩ := he
      obtain ⟨hi,hip⟩ := mem_filter.mp hi
      apply le_trans _ (active_card s t i)
      apply card_le_card
      intro j hj
      obtain ⟨hj,hjp⟩ := mem_filter.mp hj
      obtain ⟨hj',ha,_⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj',hip.trans hjp.symm,(mem_filter.mp hi).2.1,ha⟩
    · simp [not_nonempty_iff_eq_empty.mp he]
  calc
    _ = ∑ _i ∈ small s t, (1:ℕ) := by simp
    _ = ∑ p ∈ range bases, ∑ i ∈ small s t with i.minFac = p, (1:ℕ) :=
      (sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑ _p ∈ range bases, (7:ℕ) := sum_le_sum fun p _ => by simpa using hc p
    _ = _ := by simp

def unitBound (l : ℝ) := (3*h*edgeCap h)^2 / Real.exp l

lemma small_square {t l : ℝ} (hl : l ≤ t-h) {i : ℕ}
    (ha : term h i t ≠ 0) (hb : Real.log i.minFac < 3*h) :
    term h i t ^ 2 ≤ unitBound l := by
  have hd := pos
  obtain ⟨hp,hi',_⟩ := term_support ha
  have hi : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by have := hp.two_le; omega)
  have hlow : Real.exp l ≤ i := by
    rw [← Real.exp_log hi]
    exact Real.exp_le_exp.mpr (hl.trans hi'.le)
  have hm : |vm i| ≤ 3*h := by
    rw [vm, if_pos hp, abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact hb.le
  let K := fun x : ℝ => max 0 (h-|x-Real.log i|)/h^2
  have hf : 0 ≤ forward h := (Real.exp_pos _).le
  have hk : |forward h * K t - K (t+h)| ≤ edgeCap h := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg hf]
    exact add_le_add (mul_le_mul_of_nonneg_left (tent_bound hd _) hf) (tent_bound hd _)
  have he := mul_le_mul hm hk (abs_nonneg _) (le_trans (abs_nonneg _) hm)
  rw [← abs_mul] at he
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  rw [show term h i t = vm i * (forward h * K t - K (t+h)) / Real.sqrt i by
    unfold term primeTerm K; ring, div_pow, Real.sq_sqrt hi.le]
  exact div_le_div₀ (sq_nonneg _) hs (Real.exp_pos _) hlow

def off (t : ℝ) (i j : ℕ) :=
  if i.minFac = j.minFac then term h i t * term h j t else 0

lemma off_small {s : Finset ℕ} {i j : ℕ} {t : ℝ} (hi : i ∈ s) (hj : j ∈ s)
    (hne : i ≠ j) (hp : off t i j ≠ 0) : i ∈ small s t ∧ j ∈ small s t := by
  unfold off at hp
  split at hp
  next he =>
    have hl := shared_base_small hne he hp
    exact ⟨mem_filter.mpr ⟨hi,left_ne_zero_of_mul hp,hl⟩,
      mem_filter.mpr ⟨hj,right_ne_zero_of_mul hp,he ▸ hl⟩⟩
  · contradiction

theorem point_correction (s : Finset ℕ) {t l : ℝ} (hl : l ≤ t-h) :
    |sameAt s t - diagonal s (fun i => term h i t)| ≤
      (↑(bases*7 : ℕ) : ℝ)^2 * unitBound l := by
  let u := small s t
  have hu : u ⊆ s := filter_subset _ _
  have he : sameAt s t - diagonal s (fun i => term h i t) =
      ∑ i ∈ u, ∑ j ∈ u.erase i, off t i j := by
    unfold sameAt diagonal
    rw [← sum_sub_distrib]
    have hw (i : ℕ) (hi : i ∈ s) :
        (∑ j ∈ s, off t i j) - term h i t ^ 2 = ∑ j ∈ s.erase i, off t i j := by
      rw [← add_sum_erase _ (off t i) hi, show off t i i = term h i t ^ 2 by simp [off,pow_two]]
      ring
    change (∑ i ∈ s, ((∑ j ∈ s, off t i j) - term h i t ^ 2)) = _
    rw [sum_congr (show s = s from rfl) hw]
    symm
    refine (sum_congr rfl (fun i hi => sum_subset (erase_subset_erase _ hu) ?_)).trans
      (sum_subset hu ?_)
    · intro j hj hj'
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      by_contra hp
      exact hj' (mem_erase.mpr ⟨hne,(off_small (hu hi) hj hne.symm hp).2⟩)
    · intro i hi hi'
      apply sum_eq_zero
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      by_contra hp
      exact hi' (off_small hi hj hne.symm hp).1
  rw [he]
  have hb : 0 ≤ unitBound l := by unfold unitBound; positivity
  have hs (i : ℕ) (hi : i ∈ u) : term h i t ^ 2 ≤ unitBound l :=
    small_square hl (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2
  have hc : (u.card : ℝ) ≤ (↑(bases*7 : ℕ) : ℝ) := by exact_mod_cast small_card s t
  let M : ℝ := ↑(bases*7 : ℕ)
  rw [pow_two, mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ u, M * unitBound l := by
      apply sum_le_sum
      intro i hi
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ u.erase i, unitBound l := by
          apply sum_le_sum
          intro j hj
          unfold off
          split
          · rw [abs_mul]
            have hp := hs j (mem_of_mem_erase hj)
            nlinarith [hs i hi, sq_nonneg (|term h i t| - |term h j t|),
              sq_abs (term h i t), sq_abs (term h j t)]
          · simpa using hb
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast (card_erase_le : (u.erase i).card ≤ u.card)) hc) hb
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg _) hb)

def err (n : ℕ) := (↑(bases*7 : ℕ) : ℝ)^2 * unitBound (h*n-h)

theorem correction (n : ℕ) : |groupEnergy n - diag h n| ≤ err n := by
  let s := range (cutoff h h n)
  have hc := same_cont n s
  have hg : Continuous (fun r => diagonal s (cellTerm h h n r)) :=
    continuous_finset_sum _ (fun i _ => (term_cont h h n i).pow 2)
  unfold groupEnergy diag diagMean
  rw [← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  refine (intervalIntegral.integral_mono_on zero_le_one ((hc.sub hg).abs.intervalIntegrable _ _)
      (intervalIntegrable_const (c := err n)) (fun r hr => ?_)).trans ?_
  · exact point_correction s (t := cell h n r) (l := h*n-h)
      (by unfold cell; nlinarith [mul_nonneg pos.le hr.1])
  · simp

theorem err_limit : Tendsto err atTop (nhds 0) := by
  have ht : Tendsto (fun n : ℕ => h*n-h) atTop atTop :=
    tendsto_atTop.2 fun b => by
      have hm : Tendsto (fun n : ℕ => h*(n:ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop pos
      filter_upwards [hm.eventually (eventually_ge_atTop (b+h))] with n hn
      exact le_sub_iff_add_le.mpr hn
  unfold err unitBound
  simpa using (tendsto_const_nhds (x := (↑(bases*7 : ℕ) : ℝ)^2)).mul
    ((tendsto_const_nhds (x := (3*h*edgeCap h)^2)).div_atTop (Real.tendsto_exp_atTop.comp ht))

theorem paired_iff (hd : Tendsto (increment (diag h)) atTop atTop) :
    PositivePairs ↔ RiemannHypothesis := by
  refine ⟨paired_rh, fun rh => ?_⟩
  have D := Explicit.contourData pos
  have hs := (rh_iff_energy D.width D.strip D.mult D.mass).mp rh
  have hc := control_add D.tail hs
  rw [sub_add_cancel] at hc
  have hv : Controlled h (FullPowers.edge h) := by
    rw [FullPowers.edge_discrepancy]
    exact v_control hc
  obtain ⟨_,B,_,hb⟩ := hv
  have he := err_limit.eventually (gt_mem_nhds zero_lt_one)
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hd.eventually (eventually_ge_atTop (B + 2 + (endRatio h)^2)), he,
    (tendsto_add_atTop_nat 8).eventually he] with n hn ha hz
  change err n < 1 at ha
  change err (n+8) < 1 at hz
  have hm := (abs_le.mp ((correction n).trans ha.le)).2
  have hp := (abs_le.mp ((correction (n+8)).trans hz.le)).1
  rw [paired_identity]
  unfold increment at hn ⊢
  linarith only [hn,hp,hb (n+8), mul_le_mul_of_nonneg_left hm (sq_nonneg (endRatio h)),
    mul_nonneg (sq_nonneg (endRatio h)) (energy_nonneg h (FullPowers.edge h) n)]

def flatCross (n : ℕ) := energy h (flatV h + flatV h) n - 2 * energy h (flatV h) n

theorem flat_paired_negative (n : ℕ) :
    (endRatio h)^2 * flatCross n - flatCross (n+8) < 0 := by
  have hc : flatCross (n+8) = flatCross n := rfl
  have hp : 0 < flatCross n := flat_cross_positive pos n
  obtain ⟨a,b⟩ := ratio_range pos
  rw [hc]
  exact sub_neg.mpr (mul_lt_of_lt_one_left hp (by nlinarith))

def bare (n : ℕ) := increment (diag h) n - increment (energy h (FullPowers.edge h)) n

theorem paired_error : Tendsto (fun n => paired n - bare n) atTop (nhds 0) := by
  have hc : Tendsto (fun n => groupEnergy n - diag h n) atTop (nhds 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact correction n) err_limit
  have ht := (hc.comp (tendsto_add_atTop_nat 8)).sub
    ((tendsto_const_nhds (x := (endRatio h)^2)).mul hc)
  rw [mul_zero, sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, paired_identity, bare, increment]
  ring

theorem bare_iff : PositivePairs ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, δ ≤ bare n := by
  constructor
  · rintro ⟨δ,hδ,hs⟩
    refine ⟨δ/2,by positivity,?_⟩
    filter_upwards [hs,paired_error.eventually (gt_mem_nhds (half_pos hδ))] with n hn he
    change paired n - bare n < δ/2 at he
    linarith
  · rintro ⟨δ,hδ,hs⟩
    refine ⟨δ/2,by positivity,?_⟩
    filter_upwards [hs,paired_error.eventually (lt_mem_nhds (neg_neg_of_pos (half_pos hδ)))] with n hn he
    change -(δ/2) < paired n - bare n at he
    linarith

#print axioms full_cycle
#print axioms paired_rh
#print axioms paired_identity
#print axioms shared_base_small
#print axioms small_card
#print axioms small_square
#print axioms off_small
#print axioms point_correction
#print axioms correction
#print axioms err_limit
#print axioms paired_iff
#print axioms flat_paired_negative
#print axioms paired_error
#print axioms bare_iff
end Theorem11.Energy.EdgeCorrelation.Wide
