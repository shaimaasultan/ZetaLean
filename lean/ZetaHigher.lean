import ArithmeticGrowth
import ZetaExplicit
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Factorization.PrimePow

/-! A4: the higher prime powers are uniformly bounded.

ArithmeticEnergy.md, Section 4. Only `p^j` with `j ≥ 2` in the window `e^{t-h} < p^j < e^{t+h}`
contribute to `higherPowers h t`, each with weight at most `log p / (h e^{(t-h)/2})`. Chebyshev's
bound `θ(y) ≤ y log 4`, from Mathlib's `primorial_le_4_pow`, bounds the sum over each exponent, and
`u e^{-u/6} ≤ 6` makes the total uniform in `t`. No information about zeros is used. -/
noncomputable section
open Finset
namespace Theorem11.Higher

open Theorem11.Energy

/-! ### Chebyshev's bound -/

/-- `θ(n) ≤ n log 4`. -/
theorem theta_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p ≤ n * Real.log 4 := by
  have hprod : ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p =
      Real.log (primorial n : ℝ) := by
    rw [primorial, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2.ne_zero
  rw [hprod, ← Real.log_pow]
  refine Real.log_le_log (by exact_mod_cast primorial_pos n) ?_
  exact_mod_cast primorial_le_4_pow n

/-- `θ(y) ≤ y log 4` for real `y ≥ 0`. -/
theorem theta_le_real {y : ℝ} (hy : 0 ≤ y) :
    ∑ p ∈ (range (⌊y⌋₊ + 1)).filter Nat.Prime, Real.log p ≤ y * Real.log 4 :=
  (theta_le _).trans (mul_le_mul_of_nonneg_right (Nat.floor_le hy)
    (Real.log_nonneg (by norm_num)))

/-! ### The sum over prime powers with exponent at least two -/

/-- The prime powers `p^k`, `k ≥ 2`, with `log (p^k) < u`. -/
def higherSet (N : ℕ) (u : ℝ) : Finset ℕ :=
  (range N).filter fun i => IsPrimePow i ∧ ¬ i.Prime ∧ Real.log i < u

theorem exp_ge_two {i : ℕ} (hi : IsPrimePow i) (hn : ¬ i.Prime) :
    2 ≤ i.factorization i.minFac := by
  have hpr : i.minFac.Prime := Nat.minFac_prime hi.ne_one
  have hpos : 0 < i.factorization i.minFac :=
    hpr.factorization_pos_of_dvd (by have := hi.two_le; omega) (Nat.minFac_dvd i)
  by_contra hlt
  have h1 : i.factorization i.minFac = 1 := by omega
  have he := hi.minFac_pow_factorization_eq
  rw [h1, pow_one] at he
  exact hn (he ▸ hpr)

theorem log_eq {i : ℕ} (hi : IsPrimePow i) :
    Real.log i = (i.factorization i.minFac : ℝ) * Real.log i.minFac := by
  conv_lhs => rw [← hi.minFac_pow_factorization_eq]
  rw [Nat.cast_pow, Real.log_pow]

/-- Grouping by exponent: `Σ_{p^k, k ≥ 2, log p^k < u} log p ≤ log 4 (e^{u/2} + (u / log 2) e^{u/3})`. -/
theorem higher_sum_le (N : ℕ) {u : ℝ} (hu : 0 < u) :
    ∑ i ∈ higherSet N u, Real.log i.minFac ≤
      Real.log 4 * (Real.exp (u / 2) + u / Real.log 2 * Real.exp (u / 3)) := by
  set K := ⌊u / Real.log 2⌋₊ with hK
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  set g : ℕ → ℕ := fun i => i.factorization i.minFac
  have hmaps : ∀ i ∈ higherSet N u, g i ∈ Icc 2 K := by
    intro i hi
    simp only [higherSet, mem_filter, mem_range] at hi
    obtain ⟨-, hpp, hnp, hlog⟩ := hi
    refine mem_Icc.mpr ⟨exp_ge_two hpp hnp, Nat.le_floor ?_⟩
    rw [le_div_iff₀ hl2]
    have hp2 : (2 : ℝ) ≤ i.minFac := by
      exact_mod_cast (Nat.minFac_prime hpp.ne_one).two_le
    have := log_eq hpp
    have hlp : Real.log 2 ≤ Real.log i.minFac := Real.log_le_log (by norm_num) hp2
    have hk0 : (0 : ℝ) ≤ g i := Nat.cast_nonneg _
    calc (g i : ℝ) * Real.log 2 ≤ (g i : ℝ) * Real.log i.minFac :=
          mul_le_mul_of_nonneg_left hlp hk0
      _ = Real.log i := this.symm
      _ ≤ u := hlog.le
  rw [← sum_fiberwise_of_maps_to hmaps]
  -- each exponent
  have hfib : ∀ k ∈ Icc 2 K, ∑ i ∈ higherSet N u with g i = k, Real.log i.minFac ≤
      Real.exp (u / k) * Real.log 4 := by
    intro k hk
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hinj : Set.InjOn Nat.minFac ↑(filter (fun i => g i = k) (higherSet N u)) := by
      intro i hi j hj hij
      simp only [coe_filter, higherSet, mem_filter, mem_range, Set.mem_setOf_eq] at hi hj
      rw [← hi.1.2.1.minFac_pow_factorization_eq, ← hj.1.2.1.minFac_pow_factorization_eq]
      change i.minFac ^ g i = j.minFac ^ g j
      rw [hi.2, hj.2, hij]
    rw [← sum_image (f := fun p : ℕ => Real.log p) hinj]
    refine (sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Real.log_natCast_nonneg p).trans
      (theta_le_real (Real.exp_pos _).le)
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    simp only [higherSet, mem_filter, mem_range] at hi
    obtain ⟨⟨-, hpp, -, hlog⟩, hgk⟩ := hi
    have hpr := Nat.minFac_prime hpp.ne_one
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), hpr⟩
    have hp0 : (0 : ℝ) < i.minFac := by exact_mod_cast hpr.pos
    refine ((Real.log_lt_iff_lt_exp hp0).mp ?_).le
    rw [lt_div_iff₀ hkpos]
    have := log_eq hpp
    change Real.log i = (g i : ℝ) * Real.log i.minFac at this
    rw [hgk] at this
    linarith
  refine (sum_le_sum hfib).trans ?_
  -- split off `k = 2`
  have hpt : ∀ k ∈ Icc 2 K, Real.exp (u / k) * Real.log 4 ≤
      (if k = 2 then Real.exp (u / 2) * Real.log 4 else 0) + Real.exp (u / 3) * Real.log 4 := by
    intro k hk
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    split_ifs with h2
    · subst h2; norm_num; positivity
    · rw [zero_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hl4
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
      exact div_le_div_of_nonneg_left hu.le (by norm_num) hk3
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hcard : ((K + 1 - 2 : ℕ) : ℝ) ≤ u / Real.log 2 := by
    calc ((K + 1 - 2 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : K + 1 - 2 ≤ K)
      _ ≤ u / Real.log 2 := Nat.floor_le (div_nonneg hu.le hl2.le)
  have he3 : 0 ≤ Real.exp (u / 3) * Real.log 4 := by positivity
  have hfirst : (if 2 ∈ Icc 2 K then Real.exp (u / 2) * Real.log 4 else 0) ≤
      Real.exp (u / 2) * Real.log 4 := by
    split_ifs
    · exact le_rfl
    · positivity
  calc _ ≤ Real.exp (u / 2) * Real.log 4 + u / Real.log 2 * (Real.exp (u / 3) * Real.log 4) :=
        add_le_add hfirst (mul_le_mul_of_nonneg_right hcard he3)
    _ = _ := by ring

/-! ### The pointwise bound -/

theorem primeTerm_nonneg {h : ℝ} (hh : 0 < h) (n : ℕ) (t : ℝ) : 0 ≤ primeTerm h n t := by
  unfold primeTerm vm
  have : 0 ≤ (if IsPrimePow n then Real.log n.minFac else 0) := by
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  positivity

/-- A single higher prime power contributes at most `log p / (h e^{(t-h)/2})`, and only inside the
window. -/
theorem term_le {h : ℝ} (hh : 0 < h) (t : ℝ) (i : ℕ) :
    (if i.Prime then (0 : ℝ) else primeTerm h i t) ≤
      if (IsPrimePow i ∧ ¬ i.Prime ∧ Real.log i < t + h) then
        Real.log i.minFac / (h * Real.exp ((t - h) / 2)) else 0 := by
  have hR : 0 ≤ (if (IsPrimePow i ∧ ¬ i.Prime ∧ Real.log i < t + h) then
      Real.log i.minFac / (h * Real.exp ((t - h) / 2)) else 0) := by
    split_ifs
    · exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)
    · exact le_rfl
  by_cases hp : i.Prime
  · rw [if_pos hp]; exact hR
  rw [if_neg hp]
  by_cases hpp : IsPrimePow i
  swap
  · have : primeTerm h i t = 0 := by simp [primeTerm, vm, hpp]
    rw [this]; exact hR
  rcases le_or_gt (h - |t - Real.log i|) 0 with hw | hw
  · have : primeTerm h i t = 0 := by simp [primeTerm, max_eq_left hw]
    rw [this]; exact hR
  have habs := abs_lt.mp (show |t - Real.log i| < h by linarith)
  rw [if_pos ⟨hpp, hp, by linarith [habs.1]⟩]
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (by have := hpp.two_le; omega : 0 < i)
  have hsq : Real.exp ((t - h) / 2) ≤ Real.sqrt i := by
    rw [show Real.sqrt i = Real.exp (Real.log i / 2) by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hi0]; ring_nf]
    exact Real.exp_le_exp.mpr (by linarith [habs.2])
  have hE : 0 < Real.exp ((t - h) / 2) := Real.exp_pos _
  have hK : max 0 (h - |t - Real.log i|) / h ^ 2 ≤ 1 / h := by
    rw [div_le_div_iff₀ (by positivity) hh, max_eq_right hw.le]
    nlinarith [abs_nonneg (t - Real.log i)]
  unfold primeTerm vm
  rw [if_pos hpp]
  have hl := Real.log_natCast_nonneg i.minFac
  calc Real.log i.minFac / Real.sqrt i * (max 0 (h - |t - Real.log i|) / h ^ 2)
      ≤ Real.log i.minFac / Real.exp ((t - h) / 2) * (1 / h) :=
        mul_le_mul (div_le_div_of_nonneg_left hl hE hsq) hK (by positivity) (by positivity)
    _ = Real.log i.minFac / (h * Real.exp ((t - h) / 2)) := by field_simp

/-- `u e^{-u/6} ≤ 6`. -/
theorem mul_exp_neg_le (u : ℝ) : u * Real.exp (-(u / 6)) ≤ 6 := by
  have h1 := Real.add_one_le_exp (u / 6)
  have h2 : 0 < Real.exp (u / 6) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ h2]
  linarith

/-- **A4, pointwise.** `‖higherPowers h t‖ ≤ (log 4 / h) e^h (1 + 6 / log 2)` for `t ≥ 0`. -/
theorem higher_bound {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) :
    ‖higherPowers h t‖ ≤ Real.log 4 / h * Real.exp h * (1 + 6 / Real.log 2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (t + h))
  set u := t + h with hu
  have hu0 : 0 < u := by linarith
  have hfin : higherPowers h t =
      ↑(∑ i ∈ range N, if Nat.Prime i then (0 : ℝ) else primeTerm h i t) := by
    unfold higherPowers
    congr 1
    apply tsum_eq_sum
    intro i hi
    have hi' : N ≤ i := le_of_not_gt (by simpa using hi)
    have hl : Real.exp (t + h) < i := hN.trans_le (by exact_mod_cast hi')
    have ht' := (Real.log_le_iff_le_exp ((Real.exp_pos _).trans hl)).not.mpr (not_le.mpr hl)
    have hh' : h - |t - Real.log i| ≤ 0 := by linarith [neg_le_abs (t - Real.log i)]
    simp [primeTerm, max_eq_left hh']
  have hnn : 0 ≤ ∑ i ∈ range N, if Nat.Prime i then (0 : ℝ) else primeTerm h i t :=
    sum_nonneg fun i _ => by split_ifs; exacts [le_rfl, primeTerm_nonneg hh i t]
  rw [hfin, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hE : 0 < h * Real.exp ((t - h) / 2) := by positivity
  have hsum := sum_le_sum fun i (_ : i ∈ range N) => term_le hh t i
  rw [← sum_filter] at hsum
  have hset : (range N).filter (fun i : ℕ => IsPrimePow i ∧ ¬ i.Prime ∧ Real.log i < t + h) =
      higherSet N u := rfl
  rw [hset, ← sum_div] at hsum
  refine hsum.trans ?_
  rw [div_le_iff₀ hE]
  refine (higher_sum_le N hu0).trans ?_
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hm := mul_exp_neg_le u
  -- e^{u/2} = e^h e^{(t-h)/2},  e^{u/3} = e^h e^{(t-h)/2} e^{-u/6}
  have e1 : Real.exp (u / 2) = Real.exp h * Real.exp ((t - h) / 2) := by
    rw [← Real.exp_add]; congr 1; rw [hu]; ring
  have e2 : Real.exp (u / 3) = Real.exp h * Real.exp ((t - h) / 2) * Real.exp (-(u / 6)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hu]; ring
  rw [e1, e2]
  have hA : 0 ≤ Real.exp h * Real.exp ((t - h) / 2) := by positivity
  have key : u / Real.log 2 * (Real.exp h * Real.exp ((t - h) / 2) * Real.exp (-(u / 6))) ≤
      6 / Real.log 2 * (Real.exp h * Real.exp ((t - h) / 2)) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl2]
    calc u * (Real.exp h * Real.exp ((t - h) / 2) * Real.exp (-(u / 6)))
        = (u * Real.exp (-(u / 6))) * (Real.exp h * Real.exp ((t - h) / 2)) := by ring
      _ ≤ 6 * (Real.exp h * Real.exp ((t - h) / 2)) := mul_le_mul_of_nonneg_right hm hA
  calc Real.log 4 * (Real.exp h * Real.exp ((t - h) / 2) +
        u / Real.log 2 * (Real.exp h * Real.exp ((t - h) / 2) * Real.exp (-(u / 6))))
      ≤ Real.log 4 * (Real.exp h * Real.exp ((t - h) / 2) +
        6 / Real.log 2 * (Real.exp h * Real.exp ((t - h) / 2))) := by gcongr
    _ = Real.log 4 / h * Real.exp h * (1 + 6 / Real.log 2) * (h * Real.exp ((t - h) / 2)) := by
        field_simp

/-! ### Continuity and control -/

theorem higher_continuous (h : ℝ) : Continuous (higherPowers h) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (t + h))
  have hf : Continuous (fun u => ((∑ i ∈ range N,
      if Nat.Prime i then (0 : ℝ) else primeTerm h i u : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.comp (continuous_finset_sum _ fun i _ => ?_)
    split_ifs
    · exact continuous_const
    · unfold primeTerm; fun_prop
  apply hf.continuousAt.congr_of_eventuallyEq
  have ho : IsOpen {u : ℝ | Real.exp (u + h) < N} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [ho.mem_nhds hN] with u hu
  unfold higherPowers
  congr 1
  apply tsum_eq_sum
  intro i hi
  have hi' : N ≤ i := le_of_not_gt (by simpa using hi)
  have hl : Real.exp (u + h) < i := hu.trans_le (by exact_mod_cast hi')
  have ht' := (Real.log_le_iff_le_exp ((Real.exp_pos _).trans hl)).not.mpr (not_le.mpr hl)
  have hh' : h - |u - Real.log i| ≤ 0 := by linarith [neg_le_abs (u - Real.log i)]
  simp [primeTerm, max_eq_left hh']

/-- **A4.** The higher prime powers have bounded cell energy, for every width `h > 0`. -/
theorem higher_controlled {h : ℝ} (hh : 0 < h) : Controlled h (higherPowers h) :=
  control_of_bound (higher_continuous h) fun _ _ hr =>
    higher_bound hh (mul_nonneg hh.le (add_nonneg (Nat.cast_nonneg _) hr.1))

/-- **The prime-only criterion, unconditionally.** With A1–A4 proved, subexponential cell energy
of main term minus the sum over primes alone is equivalent to RH, with no other hypothesis. -/
theorem primeOnly_iff_rh {h : ℝ} (hh : 0 < h) :
    Subexp h (primeOnly h) ↔ RiemannHypothesis :=
  primeOnly_subexp_iff_rh (Theorem11.Explicit.contourData hh) (higher_controlled hh)

end Theorem11.Higher

#print axioms Theorem11.Higher.theta_le
#print axioms Theorem11.Higher.higher_sum_le
#print axioms Theorem11.Higher.term_le
#print axioms Theorem11.Higher.higher_bound
#print axioms Theorem11.Higher.higher_controlled
#print axioms Theorem11.Higher.primeOnly_iff_rh
