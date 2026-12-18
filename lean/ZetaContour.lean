import ArithmeticGrowth
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! A3.1: the kernel transform of `-ζ'/ζ` on `re s = 2`.

The triangular kernel `K_h(u) = max(0, h - |u|)/h²` of `primeTerm` has two-sided Laplace
transform `W_h(w) = (sinh(hw/2)/(hw/2))²`, the project's `weight`. Fourier inversion on a
vertical line recovers `K_h`, and expanding `-ζ'/ζ` as the von Mangoldt series on `re s = 2`
gives

  `∫ (-ζ'/ζ)(s) W_h(s - 1/2) e^{(s - 1/2) t} dξ = primeSum h t`,  `s = 2 + 2πiξ`.

This is the integral `I_2 = -Q_h` of ArithmeticEnergy.md, Section 1, with `ds/(2πi) = dξ`. -/
noncomputable section
open Set Filter Complex MeasureTheory intervalIntegral
open scoped Topology Real FourierTransform
namespace Theorem11.Contour

open Theorem11.Energy

/-- The triangular kernel of `primeTerm`. -/
def tri (h u : ℝ) : ℝ := max 0 (h - |u|) / h ^ 2

theorem tri_continuous (h : ℝ) : Continuous (tri h) := by
  unfold tri; fun_prop

theorem tri_eq_zero {h u : ℝ} (hu : h ≤ |u|) : tri h u = 0 := by
  simp [tri, max_eq_left (by linarith : h - |u| ≤ 0)]

theorem hasDerivAt_expw (w : ℂ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => exp (-(w * v))) (-w * exp (-(w * u))) u := by
  have h1 : HasDerivAt (fun v : ℝ => -(w * (v : ℂ))) (-w) u := by
    simpa using (((hasDerivAt_id u).ofReal_comp).const_mul w).neg
  have := h1.cexp
  convert this using 1
  ring

/-! ### Step 1. The Laplace transform of the triangle -/

/-- `∫_{-h}^{h} (h - |u|) e^{-wu} du`, computed with antiderivatives on each half. -/
theorem tri_interval {h : ℝ} (hh : 0 < h) (w : ℂ) :
    ∫ u in (-h)..h, ((h - |u| : ℝ) : ℂ) * exp (-(w * u)) =
      if w = 0 then (h : ℂ) ^ 2 else (exp (w * h) + exp (-(w * h)) - 2) / w ^ 2 := by
  have hsplit := (integral_add_adjacent_intervals (a := -h) (b := 0) (c := h)
    (μ := volume) (f := fun u : ℝ => ((h - |u| : ℝ) : ℂ) * exp (-(w * u))) ?_ ?_)
  rotate_left
  · exact (by fun_prop : Continuous fun u : ℝ => ((h - |u| : ℝ) : ℂ) * exp (-(w * u))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun u : ℝ => ((h - |u| : ℝ) : ℂ) * exp (-(w * u))).intervalIntegrable _ _
  rw [← hsplit]
  have hL : ∫ u in (-h)..0, ((h - |u| : ℝ) : ℂ) * exp (-(w * u)) =
      ∫ u in (-h)..0, ((h : ℂ) + u) * exp (-(w * u)) := by
    refine integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    simp only [abs_of_nonpos hu.2]
    push_cast; ring
  have hR : ∫ u in (0 : ℝ)..h, ((h - |u| : ℝ) : ℂ) * exp (-(w * u)) =
      ∫ u in (0 : ℝ)..h, ((h : ℂ) - u) * exp (-(w * u)) := by
    refine integral_congr fun u hu => ?_
    rw [uIcc_of_le hh.le] at hu
    simp only [abs_of_nonneg hu.1]
    push_cast
    ring
  rw [hL, hR]
  split_ifs with hw
  · subst hw
    simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one]
    have h1 : ∫ u in (-h)..0, ((h : ℂ) + u) = (h : ℂ) ^ 2 / 2 := by
      rw [integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => (h : ℂ) * u + (u : ℂ) ^ 2 / 2)
        (fun u _ => by
          have := ((((hasDerivAt_id u).ofReal_comp).const_mul (h : ℂ)).add
            ((((hasDerivAt_id u).ofReal_comp).pow 2).div_const 2))
          convert this using 1; simp)
        ((by fun_prop : Continuous fun u : ℝ => (h : ℂ) + u).intervalIntegrable _ _)]
      push_cast; ring
    have h2 : ∫ u in (0 : ℝ)..h, ((h : ℂ) - u) = (h : ℂ) ^ 2 / 2 := by
      rw [integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => (h : ℂ) * u - (u : ℂ) ^ 2 / 2)
        (fun u _ => by
          have := ((((hasDerivAt_id u).ofReal_comp).const_mul (h : ℂ)).sub
            ((((hasDerivAt_id u).ofReal_comp).pow 2).div_const 2))
          convert this using 1; simp)
        ((by fun_prop : Continuous fun u : ℝ => (h : ℂ) - u).intervalIntegrable _ _)]
      push_cast; ring
    rw [h1, h2]; ring
  · have hE := hasDerivAt_expw w
    -- antiderivative on `[-h, 0]`
    have h1 : ∫ u in (-h)..0, ((h : ℂ) + u) * exp (-(w * u)) =
        -(h : ℂ) / w - 1 / w ^ 2 + exp (w * h) / w ^ 2 := by
      rw [integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => -((h : ℂ) + u) * exp (-(w * u)) / w - exp (-(w * u)) / w ^ 2)
        (fun u _ => by
          have := (((((hasDerivAt_id u).ofReal_comp).const_add (h : ℂ)).neg.mul (hE u)).div_const w).sub
            ((hE u).div_const (w ^ 2))
          convert this using 1
          simp only [Pi.neg_apply, id_eq, Complex.ofReal_one]
          field_simp
          ring)
        ((by fun_prop : Continuous fun u : ℝ => ((h : ℂ) + u) * exp (-(w * u))).intervalIntegrable _ _)]
      push_cast
      simp only [mul_zero, neg_zero, Complex.exp_zero, add_zero, mul_neg, neg_neg]
      ring
    -- antiderivative on `[0, h]`
    have h2 : ∫ u in (0 : ℝ)..h, ((h : ℂ) - u) * exp (-(w * u)) =
        (h : ℂ) / w - 1 / w ^ 2 + exp (-(w * h)) / w ^ 2 := by
      rw [integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => -((h : ℂ) - u) * exp (-(w * u)) / w + exp (-(w * u)) / w ^ 2)
        (fun u _ => by
          have := (((((hasDerivAt_id u).ofReal_comp).const_sub (h : ℂ)).neg.mul (hE u)).div_const w).add
            ((hE u).div_const (w ^ 2))
          convert this using 1
          simp only [Pi.neg_apply, id_eq, Complex.ofReal_one]
          field_simp
          ring)
        ((by fun_prop : Continuous fun u : ℝ => ((h : ℂ) - u) * exp (-(w * u))).intervalIntegrable _ _)]
      push_cast
      simp only [mul_zero, neg_zero, Complex.exp_zero, sub_self, neg_zero, zero_mul, zero_div,
        sub_zero, mul_one]
      ring
    rw [h1, h2]
    ring

/-- **Laplace transform of the triangle.** `∫ K_h(u) e^{-wu} du = W_h(w)` for every `w`. -/
theorem tri_laplace {h : ℝ} (hh : 0 < h) (w : ℂ) :
    ∫ u : ℝ, (tri h u : ℂ) * exp (-(w * u)) = weight h w := by
  have hzero : ∀ u, u ∉ Ioc (-h) h → (tri h u : ℂ) * exp (-(w * u)) = 0 := by
    intro u hu
    rw [tri_eq_zero]; · simp
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with hu | hu
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_of_le (by linarith)]
  have hc : ∫ u in (-h)..h, (tri h u : ℂ) * exp (-(w * u)) =
      (1 / (h : ℂ) ^ 2) * ∫ u in (-h)..h, ((h - |u| : ℝ) : ℂ) * exp (-(w * u)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun u hu => ?_
    have hu' : |u| ≤ h := by
      rw [uIcc_of_le (by linarith)] at hu; exact abs_le.mpr hu
    simp only [tri, max_eq_right (by linarith : (0 : ℝ) ≤ h - |u|)]
    push_cast
    field_simp
  rw [hc, tri_interval hh w]
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  unfold weight
  split_ifs with hw
  · field_simp
  · have hx : (h : ℂ) * w / 2 ≠ 0 := by simp [hh0, hw]
    rw [Complex.sinh, div_pow, div_pow]
    have e1 : exp (w * h) = exp (h * w / 2) * exp (h * w / 2) := by
      rw [← Complex.exp_add]; ring_nf
    have e2 : exp (-(w * h)) = exp (-(h * w / 2)) * exp (-(h * w / 2)) := by
      rw [← Complex.exp_add]; ring_nf
    have e3 : exp (h * w / 2) * exp (-(h * w / 2)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [e1, e2]
    field_simp
    linear_combination 2 * e3

/-! ### Step 2. Decay of `W_h` on vertical lines -/

theorem norm_sinh_le (a : ℂ) : ‖Complex.sinh a‖ ≤ Real.exp |a.re| := by
  rw [Complex.sinh, norm_div, Complex.norm_ofNat]
  have h1 := norm_sub_le (exp a) (exp (-a))
  rw [Complex.norm_exp, Complex.norm_exp, neg_re] at h1
  have h2 : Real.exp a.re ≤ Real.exp |a.re| := Real.exp_le_exp.mpr (le_abs_self _)
  have h3 : Real.exp (-a.re) ≤ Real.exp |a.re| := Real.exp_le_exp.mpr (neg_le_abs _)
  linarith

/-- On the line `re z = c ≠ 0`, `‖W_h(z)‖ ≤ K / (1 + (im z)²)`. -/
theorem weight_line_bound {h c : ℝ} (hh : 0 < h) (hc : c ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, ‖weight h (c + y * I)‖ ≤ K * (1 + y ^ 2)⁻¹ := by
  set A := Real.exp (|h * c / 2|)
  set m := min (c ^ 2) 1 with hm
  have hm0 : 0 < m := lt_min (by positivity) one_pos
  refine ⟨4 * A ^ 2 / (h ^ 2 * m), by positivity, fun y => ?_⟩
  set z : ℂ := c + y * I with hz
  have hzre : z.re = c := by simp [hz]
  have hz0 : z ≠ 0 := fun h0 => hc (by rw [← hzre, h0, zero_re])
  have hnz : ‖z‖ ^ 2 = c ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hz]; ring
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have ha0 : (h : ℂ) * z / 2 ≠ 0 := by simp [hh0, hz0]
  have hsinh : ‖Complex.sinh ((h : ℂ) * z / 2)‖ ≤ A := by
    refine (norm_sinh_le _).trans (le_of_eq ?_)
    congr 2
    simp [hzre]
  have hna : ‖(h : ℂ) * z / 2‖ ^ 2 = h ^ 2 * (c ^ 2 + y ^ 2) / 4 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
      Complex.norm_ofNat, div_pow, mul_pow, hnz]
    ring
  rw [weight, if_neg hz0, norm_pow, norm_div, div_pow, hna]
  have hcy : 0 < c ^ 2 + y ^ 2 := by positivity
  have hmy : m * (1 + y ^ 2) ≤ c ^ 2 + y ^ 2 := by
    have h1 : m ≤ c ^ 2 := min_le_left _ _
    have h2 : m ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg y]
  rw [div_le_iff₀ (by positivity)]
  have hs2 : ‖Complex.sinh ((h : ℂ) * z / 2)‖ ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsinh 2
  have hkey : 4 * A ^ 2 / (h ^ 2 * m) * (1 + y ^ 2)⁻¹ * (h ^ 2 * (c ^ 2 + y ^ 2) / 4) ≥ A ^ 2 := by
    rw [ge_iff_le, show 4 * A ^ 2 / (h ^ 2 * m) * (1 + y ^ 2)⁻¹ * (h ^ 2 * (c ^ 2 + y ^ 2) / 4)
      = A ^ 2 * ((c ^ 2 + y ^ 2) / (m * (1 + y ^ 2))) by field_simp]
    have : 1 ≤ (c ^ 2 + y ^ 2) / (m * (1 + y ^ 2)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith [sq_nonneg A]
  linarith

theorem weight_line_ne {c : ℝ} (hc : c ≠ 0) (ξ : ℝ) : ((c : ℂ) + (2 * π * ξ : ℝ) * I) ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp at this
  exact hc this

theorem weight_line_continuous {h c : ℝ} (hh : 0 < h) (hc : c ≠ 0) :
    Continuous fun ξ : ℝ => weight h (c + (2 * π * ξ : ℝ) * I) := by
  have he : (fun ξ : ℝ => weight h (c + (2 * π * ξ : ℝ) * I)) = fun ξ : ℝ =>
      (Complex.sinh ((h : ℂ) * (c + (2 * π * ξ : ℝ) * I) / 2) /
        ((h : ℂ) * (c + (2 * π * ξ : ℝ) * I) / 2)) ^ 2 := by
    funext ξ
    rw [weight, if_neg (weight_line_ne hc ξ)]
  rw [he]
  refine (Continuous.div (by fun_prop) (by fun_prop) fun ξ => ?_).pow 2
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  exact div_ne_zero (mul_ne_zero hh0 (weight_line_ne hc ξ)) two_ne_zero

/-- `ξ ↦ W_h(c + 2πiξ)` is integrable for `c ≠ 0`. -/
theorem weight_line_integrable {h c : ℝ} (hh : 0 < h) (hc : c ≠ 0) :
    Integrable fun ξ : ℝ => weight h (c + (2 * π * ξ : ℝ) * I) := by
  obtain ⟨K, hK, hb⟩ := weight_line_bound hh hc
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul K)
    (weight_line_continuous hh hc).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  refine (hb _).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hK)
  have : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
  have h2 : (2 * π * ξ) ^ 2 = (2 * π) ^ 2 * ξ ^ 2 := by ring
  rw [h2]
  nlinarith [sq_nonneg ξ]

/-! ### Step 3. Fourier inversion -/

/-- **Inversion on a vertical line.** For `c ≠ 0`,
`∫ W_h(c + 2πiξ) e^{(c + 2πiξ) u} dξ = K_h(u)`. -/
theorem tri_inversion {h c : ℝ} (hh : 0 < h) (hc : c ≠ 0) (u : ℝ) :
    ∫ ξ : ℝ, weight h (c + (2 * π * ξ : ℝ) * I) * exp ((c + (2 * π * ξ : ℝ) * I) * u) =
      tri h u := by
  let g : ℝ → ℂ := fun v => (tri h v : ℂ) * exp (-((c : ℂ) * v))
  have hgc : Continuous g := by
    have := tri_continuous h
    fun_prop
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -h) (b := h)) fun v hv => ?_
    simp only [mem_Icc, not_and_or, not_le] at hv
    have hv' : h ≤ |v| := by
      rcases hv with hv | hv
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [g, tri_eq_zero hv']
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hF : ∀ ξ, 𝓕 g ξ = weight h (c + (2 * π * ξ : ℝ) * I) := by
    intro ξ
    rw [Real.fourierIntegral_real_eq_integral_exp_smul, ← tri_laplace hh]
    congr 1
    funext v
    simp only [g, smul_eq_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hFi : Integrable (𝓕 g) := by
    rw [show 𝓕 g = fun ξ => weight h (c + (2 * π * ξ : ℝ) * I) from funext hF]
    exact weight_line_integrable hh hc
  have hinv := congrFun (hgc.fourier_inversion hgi hFi) u
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,
    Real.fourierIntegral_real_eq_integral_exp_smul] at hinv
  have hrw : (fun ξ : ℝ => weight h (c + (2 * π * ξ : ℝ) * I) * exp ((c + (2 * π * ξ : ℝ) * I) * u))
      = fun ξ : ℝ => exp ((c : ℂ) * u) *
        (exp (↑(-2 * π * ξ * -u) * I) • 𝓕 g ξ) := by
    funext ξ
    rw [hF, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, mul_comm _ (weight h _)]
    congr 2
    push_cast
    ring
  rw [hrw, MeasureTheory.integral_const_mul, hinv]
  simp only [g]
  rw [mul_left_comm, ← Complex.exp_add]
  simp

/-- `ξ ↦ W_h(z) e^{zu}`, `z = c + 2πiξ`, is integrable, with integral of the norm
`e^{cu} ∫ ‖W_h‖`. -/
theorem line_integrable {h c : ℝ} (hh : 0 < h) (hc : c ≠ 0) (u : ℝ) :
    Integrable fun ξ : ℝ =>
      weight h (c + (2 * π * ξ : ℝ) * I) * exp ((c + (2 * π * ξ : ℝ) * I) * u) := by
  refine Integrable.mono' ((weight_line_integrable hh hc).norm.mul_const (Real.exp (c * u)))
    ((weight_line_continuous hh hc).mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => le_of_eq ?_)
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp

/-! ### Step 4. The von Mangoldt series on `re s = 2` -/

/-- The point `z = s - 1/2` on the line `re s = 2`. -/
def zL (ξ : ℝ) : ℂ := ((3 / 2 : ℝ) : ℂ) + (2 * π * ξ : ℝ) * I

theorem zL_re (ξ : ℝ) : (zL ξ + 1 / 2).re = 2 := by
  simp [zL]; norm_num

/-- The von Mangoldt function as a complex sequence. -/
def vmC (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ)

theorem vm_eq (n : ℕ) : vm n = ArithmeticFunction.vonMangoldt n := by
  rw [vm, ArithmeticFunction.vonMangoldt_apply]

/-- The `n`-th term of the exchanged series. -/
def lineTerm (h t : ℝ) (n : ℕ) (ξ : ℝ) : ℂ :=
  ((vm n / Real.sqrt n : ℝ) : ℂ) * (weight h (zL ξ) * exp (zL ξ * (t - Real.log n)))

theorem lineTerm_eq (h t : ℝ) (n : ℕ) (ξ : ℝ) :
    lineTerm h t n ξ = LSeries.term vmC (zL ξ + 1 / 2) n * (weight h (zL ξ) * exp (zL ξ * t)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [lineTerm, vm, LSeries.term_zero]
  rw [LSeries.term_of_ne_zero hn, lineTerm, vmC, ← vm_eq]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hnpos]
  set L := Real.log n
  set z := zL ξ
  have e1 : exp ((L : ℂ) * (z + 1 / 2)) = exp ((L : ℂ) * (1 / 2)) * exp ((L : ℂ) * z) := by
    rw [← Complex.exp_add]; ring_nf
  have e2 : exp (z * t) = exp (z * ((t : ℂ) - L)) * exp ((L : ℂ) * z) := by
    rw [← Complex.exp_add]; ring_nf
  rw [e1, e2]
  push_cast
  have ha := Complex.exp_ne_zero ((L : ℂ) * (1 / 2))
  have hb := Complex.exp_ne_zero ((L : ℂ) * z)
  field_simp

/-- **A3.1.** On `re s = 2`, with `s = 2 + 2πiξ`,
`∫ (-ζ'/ζ)(s) W_h(s - 1/2) e^{(s - 1/2) t} dξ = primeSum h t`. -/
theorem prime_line {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ∫ ξ : ℝ, (-deriv riemannZeta (zL ξ + 1 / 2) / riemannZeta (zL ξ + 1 / 2)) *
      (weight h (zL ξ) * exp (zL ξ * t)) = (primeSum h t : ℂ) := by
  have hc : (3 / 2 : ℝ) ≠ 0 := by norm_num
  have hsum : ∀ ξ, ∑' n, lineTerm h t n ξ =
      (-deriv riemannZeta (zL ξ + 1 / 2) / riemannZeta (zL ξ + 1 / 2)) *
        (weight h (zL ξ) * exp (zL ξ * t)) := by
    intro ξ
    simp_rw [lineTerm_eq]
    rw [tsum_mul_right]
    congr 1
    exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by rw [zL_re]; norm_num)
  have hGi : ∀ n, Integrable (lineTerm h t n) := by
    intro n
    refine ((line_integrable hh hc (t - Real.log n)).const_mul
      ((vm n / Real.sqrt n : ℝ) : ℂ)).congr (Eventually.of_forall fun ξ => ?_)
    simp only [lineTerm, zL]
    push_cast
    ring
  have hint : ∀ n, ∫ ξ, lineTerm h t n ξ = primeTerm h n t := by
    intro n
    simp only [lineTerm, zL]
    rw [MeasureTheory.integral_const_mul]
    have := tri_inversion hh hc (t - Real.log n)
    push_cast at this ⊢
    rw [this, primeTerm, tri]
    push_cast
    ring
  have hnorm : ∀ n, ∫ ξ, ‖lineTerm h t n ξ‖ =
      ‖LSeries.term vmC 2 n‖ * ∫ ξ, ‖weight h (zL ξ) * exp (zL ξ * t)‖ := by
    intro n
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext ξ
    rw [lineTerm_eq, norm_mul, LSeries.norm_term_eq, LSeries.norm_term_eq, zL_re]
    norm_num
  have hLS : LSeriesSummable vmC 2 := ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hS : Summable fun n => ∫ ξ, ‖lineTerm h t n ξ‖ := by
    simp_rw [hnorm]
    exact (summable_norm_iff.mpr hLS).mul_right _
  have hfun : (fun ξ : ℝ => (-deriv riemannZeta (zL ξ + 1 / 2) / riemannZeta (zL ξ + 1 / 2)) *
      (weight h (zL ξ) * exp (zL ξ * t))) = fun ξ => ∑' n, lineTerm h t n ξ :=
    funext fun ξ => (hsum ξ).symm
  rw [hfun, ← integral_tsum_of_summable_integral_norm hGi hS]
  simp_rw [hint]
  push_cast [primeSum]
  rfl

end Theorem11.Contour

#print axioms Theorem11.Contour.tri_laplace
#print axioms Theorem11.Contour.weight_line_integrable
#print axioms Theorem11.Contour.tri_inversion
#print axioms Theorem11.Contour.prime_line
