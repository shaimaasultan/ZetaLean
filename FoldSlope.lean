import FoldBridge

/-! Kernel and finite-sum estimates for the area bound in FoldSlope.md. -/
noncomputable section
open Real
namespace Theorem11.CenteredWave
open CotPhase

theorem kernel_norm (s : ℂ) :
    ‖W (π/2) s‖ = (1/2) * Real.exp
      (1 - Real.cos (π/2*(s.re-1/2)) * Real.cosh (π/2*s.im)) := by
  have h : ((π/2 : ℝ):ℂ)*(s-1/2) =
      ((π/2*(s.re-1/2):ℝ):ℂ) + ((π/2*s.im:ℝ):ℂ)*Complex.I := by
    push_cast
    linear_combination -(π:ℂ)/2 * (Complex.re_add_im s)
  rw [W, norm_mul, Complex.norm_exp, h, Complex.cos_add, Complex.cos_mul_I,
    Complex.sin_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, add_zero]
  norm_num

theorem strip_decay (s : ℂ) (hs : |s.re-1/2| ≤ 1/2) :
    ‖W (π/2) s‖ ≤ (1/2)*Real.exp (1 - 7/10*Real.cosh (π/2*s.im)) := by
  have hu : |π/2*(s.re-1/2)| ≤ π/4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < π/2)]
    nlinarith [Real.pi_pos]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_pos] : π/4 ≤ π) hu
  rw [Real.cos_abs, Real.cos_pi_div_four] at hc
  have ht : 7/10 ≤ Real.cos (π/2*(s.re-1/2)) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [kernel_norm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub_left
    (mul_le_mul_of_nonneg_right ht (Real.cosh_pos _).le) 1)) (by norm_num)

/-- Clip each singularity before applying weighted Cauchy-Schwarz.
No separation between distinct zeros is needed. -/
theorem clipped_sum {ι : Type*} (S : Finset ι) (a f : ι → ℝ) (x M : ℝ)
    (hx : 0 ≤ x) (hM : 0 ≤ M) (ha : ∀ i ∈ S, 0 ≤ a i)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hs : ∑ i ∈ S, a i ≤ 1)
    (h : x ≤ ∑ i ∈ S, a i * f i) :
    min M x ^ 2 ≤ ∑ i ∈ S, a i * (min (M / a i) (f i)) ^ 2 := by
  let g := fun i => min (M / a i) (f i)
  have hn (i) (hi : i ∈ S) : 0 ≤ a i * g i :=
    mul_nonneg (ha i hi) (le_min (div_nonneg hM (ha i hi)) (hf i hi))
  have hb : min M x ≤ ∑ i ∈ S, a i * g i := by
    by_cases hi : ∃ i ∈ S, M < a i * f i
    · obtain ⟨i,hi,hi'⟩ := hi
      have hp : 0 < a i := (ha i hi).lt_of_ne (by
        intro he
        rw [← he, zero_mul] at hi'
        linarith)
      apply le_trans (min_le_left _ _)
      apply le_trans _ (Finset.single_le_sum hn hi)
      rw [show g i = M / a i from min_eq_left ((div_le_iff₀ hp).mpr (by linarith)),
        mul_div_cancel₀ _ hp.ne']
    · push Not at hi
      refine (min_le_right M x).trans (h.trans (Finset.sum_le_sum ?_))
      intro i hiS
      unfold g
      rw [mul_min_of_nonneg _ _ (ha i hiS)]
      rcases (ha i hiS).eq_or_lt with he|hp
      · simp [← he]
      rw [mul_div_cancel₀ _ hp.ne', min_eq_right (hi i hiS)]
  let u := min M x
  have hu : 0 ≤ u := le_min hM hx
  have e : ∑ i ∈ S, (2*u*(a i*g i) - u^2*a i) ≤ ∑ i ∈ S, a i*g i^2 := by
    apply Finset.sum_le_sum
    intro i hi
    nlinarith [mul_nonneg (ha i hi) (sq_nonneg (u-g i))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at e
  apply le_trans _ e
  change u^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hb hu, mul_le_mul_of_nonneg_left hs (sq_nonneg u),
    show min M x = u from rfl]

/-- Pass from the integrated level-set inequality to a uniform tail bound. -/
theorem level_bound {u mass C : ℝ} (hm : 0 ≤ mass)
    (h : u * mass ≤ C * Real.sqrt mass) (hu : 0 ≤ u) :
    u^2 * mass ≤ C^2 := by
  rcases hm.eq_or_lt with he | hp
  · rw [← he, mul_zero]
    exact sq_nonneg _
  have hs : u * Real.sqrt mass ≤ C := by
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hp)).mp
    rw [mul_assoc, Real.mul_self_sqrt hm]
    exact h
  have hb := pow_le_pow_left₀ (by positivity : 0 ≤ u * Real.sqrt mass) hs 2
  rwa [mul_pow, Real.sq_sqrt hm] at hb

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.level_bound
#print axioms Theorem11.CenteredWave.strip_decay
#print axioms Theorem11.CenteredWave.clipped_sum
