import ZetaResidue
import ZetaContour
import FullPowers
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! A3.4: the explicit formula and `ContourData h zeroMult`.

The rectangle identity of A3.3 is taken to the limit along the zero-free heights of A3.2. The
right side gives `primeSum` by A3.1, the horizontal sides vanish, the left side on `re s = -1/2`
is `O(e^{-t})`, and the zero sums converge to `signal h zeroMult`. -/
noncomputable section
open Set Filter Complex MeasureTheory intervalIntegral
open scoped Topology Real Interval
namespace Theorem11.Explicit

open Theorem11.Energy Theorem11.Zeros Theorem11.LogDeriv Theorem11.Residue Theorem11.Contour

/-! ### The two vertical lines -/

theorem zeta_ne_zero_right (y : ℝ) : riemannZeta ((2 : ℝ) + y * I) ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re (by simp)

/-- `ζ'/ζ` is bounded on `re s = 2`. -/
theorem logDeriv_right_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ,
    ‖deriv riemannZeta ((2 : ℝ) + y * I) / riemannZeta ((2 : ℝ) + y * I)‖ ≤ B := by
  have hLS : LSeriesSummable vmC 2 := ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hS : Summable fun n => ‖LSeries.term vmC 2 n‖ := summable_norm_iff.mpr hLS
  refine ⟨∑' n, ‖LSeries.term vmC 2 n‖, tsum_nonneg fun _ => norm_nonneg _, fun y => ?_⟩
  set s : ℂ := (2 : ℝ) + y * I
  have hre : s.re = 2 := by simp [s]
  have hL : LSeries vmC s = -deriv riemannZeta s / riemannZeta s :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by rw [hre]; norm_num)
  have hnorm : ∀ n, ‖LSeries.term vmC s n‖ = ‖LSeries.term vmC 2 n‖ := fun n => by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hre]; norm_num
  have hS' : Summable fun n => ‖LSeries.term vmC s n‖ := by simpa [hnorm] using hS
  calc ‖deriv riemannZeta s / riemannZeta s‖ = ‖LSeries vmC s‖ := by
        rw [hL, neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term vmC s n‖ := norm_tsum_le_tsum_norm hS'
    _ = ∑' n, ‖LSeries.term vmC 2 n‖ := by simp [hnorm]

theorem phi_line (h t c y : ℝ) :
    Residue.phi h t ((c : ℂ) + y * I) =
      weight h (((c - 1 / 2 : ℝ) : ℂ) + y * I) * exp ((((c - 1 / 2 : ℝ) : ℂ) + y * I) * t) := by
  unfold Residue.phi
  rw [show (c : ℂ) + y * I - 1 / 2 = ((c - 1 / 2 : ℝ) : ℂ) + y * I by push_cast; ring]

theorem norm_exp_line (a y t : ℝ) : ‖exp (((a : ℂ) + y * I) * t)‖ = Real.exp (a * t) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- `Gt` is continuous along a vertical line that avoids the zeros and the pole. -/
theorem Gt_line_continuous {h : ℝ} (hh : 0 < h) (t c : ℝ)
    (hne : ∀ y : ℝ, ((c : ℂ) + y * I) ≠ 1 ∧ riemannZeta ((c : ℂ) + y * I) ≠ 0) :
    Continuous fun y : ℝ => Gt h t ((c : ℂ) + y * I) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hl : Continuous fun y : ℝ => ((c : ℂ) + y * I) := by fun_prop
  refine ContinuousAt.comp (g := Gt h t) ?_ hl.continuousAt
  unfold Gt
  exact ((logDeriv_continuousAt (hne y).1 (hne y).2).neg).mul
    (phi_differentiable hh.ne' t _).continuousAt

/-- The right line is integrable. -/
theorem right_integrable {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Integrable fun y : ℝ => Gt h t ((2 : ℝ) + y * I) := by
  obtain ⟨B, hB, hb⟩ := logDeriv_right_bound
  obtain ⟨K, hK, hk⟩ := weight_line_bound hh (c := 3 / 2) (by norm_num)
  have hc := Gt_line_continuous hh t 2 fun y => ⟨fun h1 => by
    have := congrArg Complex.re h1; simp at this, zeta_ne_zero_right y⟩
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul (B * K * Real.exp (3 / 2 * t))))
    hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  unfold Gt
  rw [norm_mul, norm_neg, phi_line, norm_mul, norm_exp_line]
  rw [show ((2 : ℝ) - 1 / 2) = 3 / 2 by norm_num]
  calc _ ≤ B * (K * (1 + y ^ 2)⁻¹ * Real.exp (3 / 2 * t)) :=
        mul_le_mul (hb y) (mul_le_mul_of_nonneg_right (hk y) (Real.exp_pos _).le)
          (by positivity) hB
    _ = B * K * Real.exp (3 / 2 * t) * (1 + y ^ 2)⁻¹ := by ring

/-- `log (2 + |y|) / (1 + y²) ≤ C (1 + y²)^{-3/4}`. -/
theorem log_div_bound (y : ℝ) :
    Real.log (2 + |y|) * (1 + y ^ 2)⁻¹ ≤
      4 * (16 : ℝ) ^ (1 / 4 : ℝ) * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
  set u : ℝ := 1 + y ^ 2 with hu
  have hu1 : 1 ≤ u := by rw [hu]; nlinarith [sq_nonneg y]
  have hu0 : 0 < u := by linarith
  set x : ℝ := 2 + |y| with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxu : x ≤ 16 * u := by
    rw [hx, hu]
    have : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    linarith [sq_nonneg y]
  have hlog : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (x ^ (1 / 4 : ℝ)) = 1 / 4 * Real.log x := Real.log_rpow hx0 _
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1 / 4 : ℝ))
    linarith
  have hpow : x ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hu0.le]
    exact Real.rpow_le_rpow hx0.le hxu (by norm_num)
  have hnorm : (1 : ℝ) + ‖y‖ ^ 2 = u := by rw [hu, Real.norm_eq_abs, sq_abs]
  have hexp : u ^ (-(3 / 2 : ℝ) / 2) = u ^ (1 / 4 : ℝ) * u⁻¹ := by
    rw [show (-(3 / 2 : ℝ) / 2) = 1 / 4 - 1 by norm_num, Real.rpow_sub hu0, Real.rpow_one,
      div_eq_mul_inv]
  rw [hnorm, hexp]
  have hinv : 0 < u⁻¹ := inv_pos.mpr hu0
  calc Real.log x * u⁻¹ ≤ (4 * x ^ (1 / 4 : ℝ)) * u⁻¹ := by gcongr
    _ ≤ (4 * ((16 : ℝ) ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ))) * u⁻¹ := by gcongr
    _ = _ := by ring

/-- The left line is integrable, and its norm integral factors as `e^{-t} C₀`. -/
theorem left_integrable {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Integrable fun y : ℝ => Gt h t ((-1 / 2 : ℝ) + y * I) := by
  obtain ⟨C, hC, hb⟩ := zeta_logDeriv_left
  obtain ⟨K, hK, hk⟩ := weight_line_bound hh (c := -1) (by norm_num)
  have hne : ∀ y : ℝ, (((-1 / 2 : ℝ) : ℂ) + y * I) ≠ 1 ∧
      riemannZeta (((-1 / 2 : ℝ) : ℂ) + y * I) ≠ 0 := fun y =>
    ⟨fun h1 => by have := congrArg Complex.re h1; simp at this; linarith,
      by simpa using zeta_ne_zero_left y⟩
  have hc := Gt_line_continuous hh t (-1 / 2) hne
  have hint : Integrable (fun y : ℝ => ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  refine Integrable.mono' (hint.const_mul (C * K * Real.exp (-1 * t) * (4 * (16 : ℝ) ^ (1 / 4 : ℝ))))
    hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  unfold Gt
  rw [norm_mul, norm_neg, phi_line, norm_mul, norm_exp_line]
  rw [show ((-1 / 2 : ℝ) - 1 / 2) = -1 by norm_num]
  have h3 := log_div_bound y
  have hl0 : 0 ≤ Real.log (2 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
  have hb' : ‖deriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + y * I) /
      riemannZeta (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ C * Real.log (2 + |y|) := by
    have := hb y; push_cast at this ⊢; exact this
  calc _ ≤ (C * Real.log (2 + |y|)) * (K * (1 + y ^ 2)⁻¹ * Real.exp (-1 * t)) :=
        mul_le_mul hb' (mul_le_mul_of_nonneg_right (hk y) (Real.exp_pos _).le)
          (by positivity) (by positivity)
    _ = C * K * Real.exp (-1 * t) * (Real.log (2 + |y|) * (1 + y ^ 2)⁻¹) := by ring
    _ ≤ C * K * Real.exp (-1 * t) *
          (4 * (16 : ℝ) ^ (1 / 4 : ℝ) * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-! ### The horizontal sides -/

/-- `‖W_h(z)‖ ≤ K / (im z)²` for `|re z| ≤ 3/2`, `|im z| ≥ 1`. -/
theorem weight_strip_bound {h : ℝ} (hh : 0 < h) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ,
    |z.re| ≤ 3 / 2 → 1 ≤ |z.im| → ‖weight h z‖ ≤ K * (z.im ^ 2)⁻¹ := by
  refine ⟨4 * Real.exp (3 * h / 2) / h ^ 2, by positivity, fun z hre him => ?_⟩
  have hz : z ≠ 0 := fun h0 => by rw [h0] at him; simp at him; linarith
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set u : ℂ := (h : ℂ) * z / 2 with hu
  have hu0 : u ≠ 0 := by simp [hu, hh0, hz]
  have hsinh : ‖Complex.sinh u‖ ≤ Real.exp (3 * h / 4) := by
    refine (norm_sinh_le u).trans (Real.exp_le_exp.mpr ?_)
    have : u.re = h * z.re / 2 := by simp [hu]
    rw [this, abs_div, abs_mul, abs_of_pos hh, abs_two]
    nlinarith
  have hnu : h * |z.im| / 2 ≤ ‖u‖ := by
    have : u.im = h * z.im / 2 := by simp [hu]
    have h2 := abs_im_le_norm u
    rw [this, abs_div, abs_mul, abs_of_pos hh, abs_two] at h2
    exact h2
  have hpos : 0 < h * |z.im| / 2 := by positivity
  rw [weight, if_neg hz, ← hu, norm_pow, norm_div]
  have hy2 : 0 < z.im ^ 2 := by nlinarith [sq_abs z.im]
  rw [div_pow, div_le_iff₀ (by positivity)]
  have hs2 : ‖Complex.sinh u‖ ^ 2 ≤ Real.exp (3 * h / 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) hsinh 2
    rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (3 * h / 4) = 3 * h / 2 by push_cast; ring]
      at this
  have hu2 : (h * |z.im| / 2) ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hpos.le hnu 2
  have hkey : 4 * Real.exp (3 * h / 2) / h ^ 2 * (z.im ^ 2)⁻¹ * (h * |z.im| / 2) ^ 2 =
      Real.exp (3 * h / 2) := by
    have hyne : z.im ≠ 0 := fun h0 => by rw [h0] at him; simp at him; linarith
    rw [div_pow, mul_pow, sq_abs]; field_simp; ring
  calc ‖Complex.sinh u‖ ^ 2 ≤ Real.exp (3 * h / 2) := hs2
    _ = 4 * Real.exp (3 * h / 2) / h ^ 2 * (z.im ^ 2)⁻¹ * (h * |z.im| / 2) ^ 2 := hkey.symm
    _ ≤ 4 * Real.exp (3 * h / 2) / h ^ 2 * (z.im ^ 2)⁻¹ * ‖u‖ ^ 2 := by gcongr

/-- `log² y ≤ 4 y` for `y ≥ 1`. -/
theorem log_sq_le {y : ℝ} (hy : 1 ≤ y) : Real.log y ^ 2 ≤ 4 * y := by
  have hy0 : 0 < y := by linarith
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy0.le]; ring
  have h2 := Real.log_le_sub_one_of_pos hs
  have h3 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h4 : Real.log y ≤ 2 * Real.sqrt y := by linarith
  have h5 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
  nlinarith

/-- **The horizontal sides vanish.** Along heights `T_k` with `|T_k| ≥ k + 4` where
`‖ζ'/ζ‖ ≤ C log² (k + 6)` on `-1/2 ≤ re s ≤ 2`, the horizontal integrals tend to `0`. -/
theorem horiz_tendsto {h : ℝ} (hh : 0 < h) (t : ℝ) {C : ℝ} (hC : 0 ≤ C) (Tk : ℕ → ℝ)
    (hT : ∀ k : ℕ, (k : ℝ) + 4 ≤ |Tk k|)
    (hb : ∀ k : ℕ, ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 2 →
      ‖deriv riemannZeta (σ + Tk k * I) / riemannZeta (σ + Tk k * I)‖ ≤
        C * Real.log (1 + ((k : ℝ) + 5)) ^ 2) :
    Tendsto (fun k : ℕ => ∫ x in (-1 / 2 : ℝ)..2, Gt h t (x + Tk k * I)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hw⟩ := weight_strip_bound hh
  set E := Real.exp (3 / 2 * |t|)
  refine squeeze_zero_norm (a := fun k : ℕ => 20 * C * K * E / ((k : ℝ) + 1)) (fun k => ?_)
    (by
      have := (tendsto_const_div_atTop_nhds_zero_nat (20 * C * K * E)).comp
        (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this)
  have hk4 : (4 : ℝ) ≤ (k : ℝ) + 4 := by linarith [k.cast_nonneg (α := ℝ)]
  have hTk := hT k
  set L := Real.log (1 + ((k : ℝ) + 5))
  have hL : L ^ 2 ≤ 4 * ((k : ℝ) + 6) := by
    have := log_sq_le (y := 1 + ((k : ℝ) + 5)) (by linarith [k.cast_nonneg (α := ℝ)])
    linarith
  have hpt : ∀ x ∈ Ι (-1 / 2 : ℝ) 2, ‖Gt h t (x + Tk k * I)‖ ≤
      C * L ^ 2 * (K * (Tk k ^ 2)⁻¹ * E) := by
    intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    unfold Gt
    rw [norm_mul, norm_neg, phi_line, norm_mul, norm_exp_line]
    have h1 := hb k x hx.1.le hx.2
    have h2 := hw (((x - 1 / 2 : ℝ) : ℂ) + Tk k * I) (by
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
        add_zero]
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by simp; linarith)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add,
      add_zero] at h2
    have h3 : Real.exp ((x - 1 / 2) * t) ≤ E := by
      refine Real.exp_le_exp.mpr ?_
      have : |x - 1 / 2| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      calc (x - 1 / 2) * t ≤ |(x - 1 / 2) * t| := le_abs_self _
        _ = |x - 1 / 2| * |t| := abs_mul _ _
        _ ≤ 3 / 2 * |t| := by gcongr
    exact mul_le_mul h1 (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)) (by positivity)
      (by positivity)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  refine hint.trans ?_
  have hT2 : ((k : ℝ) + 4) ^ 2 ≤ Tk k ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) hTk 2
    rwa [sq_abs] at this
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfrac : ((k : ℝ) + 6) * (Tk k ^ 2)⁻¹ ≤ 2 / ((k : ℝ) + 1) := by
    rw [mul_inv_le_iff₀ (by nlinarith), div_mul_eq_mul_div, le_div_iff₀ hk1]
    nlinarith
  have habs : |(2 : ℝ) - -1 / 2| = 5 / 2 := by norm_num
  rw [habs]
  have hCKE : 0 ≤ C * K * E := by positivity
  calc C * L ^ 2 * (K * (Tk k ^ 2)⁻¹ * E) * (5 / 2)
      = 5 / 2 * (C * K * E) * (L ^ 2 * (Tk k ^ 2)⁻¹) := by ring
    _ ≤ 5 / 2 * (C * K * E) * (4 * (((k : ℝ) + 6) * (Tk k ^ 2)⁻¹)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc L ^ 2 * (Tk k ^ 2)⁻¹ ≤ 4 * ((k : ℝ) + 6) * (Tk k ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hL (by positivity)
          _ = 4 * (((k : ℝ) + 6) * (Tk k ^ 2)⁻¹) := by ring
    _ ≤ 5 / 2 * (C * K * E) * (4 * (2 / ((k : ℝ) + 1))) := by gcongr
    _ = 20 * C * K * E / ((k : ℝ) + 1) := by ring

/-! ### The left line as a function of `t` -/

/-- A pointwise bound on the left line, uniform in `t`. -/
theorem left_pointwise {h : ℝ} (hh : 0 < h) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t y : ℝ,
    ‖Gt h t ((-1 / 2 : ℝ) + y * I)‖ ≤
      A * Real.exp (-t) * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
  obtain ⟨C, hC, hb⟩ := zeta_logDeriv_left
  obtain ⟨K, hK, hk⟩ := weight_line_bound hh (c := -1) (by norm_num)
  refine ⟨C * K * (4 * (16 : ℝ) ^ (1 / 4 : ℝ)), by positivity, fun t y => ?_⟩
  unfold Gt
  rw [norm_mul, norm_neg, phi_line, norm_mul, norm_exp_line]
  rw [show ((-1 / 2 : ℝ) - 1 / 2) = -1 by norm_num, neg_one_mul]
  have h3 := log_div_bound y
  have hl0 : 0 ≤ Real.log (2 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
  have hb' : ‖deriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + y * I) /
      riemannZeta (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ C * Real.log (2 + |y|) := by
    have := hb y; push_cast at this ⊢; exact this
  have hk' : ‖weight h (((-1 : ℝ) : ℂ) + y * I)‖ ≤ K * (1 + y ^ 2)⁻¹ := hk y
  calc _ ≤ (C * Real.log (2 + |y|)) * (K * (1 + y ^ 2)⁻¹ * Real.exp (-t)) :=
        mul_le_mul hb' (mul_le_mul_of_nonneg_right hk' (Real.exp_pos _).le)
          (by positivity) (by positivity)
    _ = C * K * Real.exp (-t) * (Real.log (2 + |y|) * (1 + y ^ 2)⁻¹) := by ring
    _ ≤ C * K * Real.exp (-t) *
          (4 * (16 : ℝ) ^ (1 / 4 : ℝ) * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem bracket_integrable :
    Integrable (fun y : ℝ => ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) :=
  integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)

/-- **The left line is `O(e^{-t})`.** -/
theorem left_bound {h : ℝ} (hh : 0 < h) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ,
    ‖∫ y : ℝ, Gt h t ((-1 / 2 : ℝ) + y * I)‖ ≤ B * Real.exp (-t) := by
  obtain ⟨A, hA, hp⟩ := left_pointwise hh
  set I₀ := ∫ y : ℝ, ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun y => by positivity
  refine ⟨A * I₀, by positivity, fun t => ?_⟩
  have h1 := norm_integral_le_of_norm_le (bracket_integrable.const_mul (A * Real.exp (-t)))
    (Eventually.of_forall fun y => (hp t y).trans_eq (by ring))
  rw [MeasureTheory.integral_const_mul] at h1
  calc _ ≤ _ := h1
    _ = A * I₀ * Real.exp (-t) := by ring

/-! ### The right line -/

/-- **The right line is the prime sum** (A3.1 after `y = 2πξ`). -/
theorem right_line {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ∫ y : ℝ, Gt h t ((2 : ℝ) + y * I) = 2 * π * (primeSum h t : ℂ) := by
  have hp := prime_line hh t
  set g : ℝ → ℂ := fun y => Gt h t ((2 : ℝ) + y * I) with hg
  have hfun : (fun ξ : ℝ => (-deriv riemannZeta (zL ξ + 1 / 2) / riemannZeta (zL ξ + 1 / 2)) *
      (weight h (zL ξ) * exp (zL ξ * t))) = fun ξ => g (2 * π * ξ) := by
    funext ξ
    have e1 : zL ξ + 1 / 2 = ((2 : ℝ) : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I := by
      unfold zL; push_cast; ring
    have e2 : ((2 : ℝ) : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I - 1 / 2 = zL ξ := by
      unfold zL; push_cast; ring
    simp only [hg, Gt, Residue.phi]
    rw [e1, e2]
    ring
  rw [hfun, Measure.integral_comp_mul_left, Complex.real_smul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)] at hp
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← hp]
  push_cast
  field_simp

/-! ### The zero sums -/

theorem center_re (i : ZeroPoint) :
    -1 / 2 ≤ (Energy.center i).re ∧ (Energy.center i).re ≤ 1 / 2 := by
  have hs := strip i
  have he : (Energy.center i).re = i.val.re - 1 / 2 := by norm_num [Energy.center]
  rw [he]; constructor <;> linarith [hs.1, hs.2]

theorem signal_eq (h t : ℝ) :
    signal h zeroMult t = ∑' i : ZeroPoint, (analyticOrderNatAt riemannZeta i.val : ℂ) *
      Residue.phi h t i.val := by
  unfold signal modes coeff Energy.center zeroMult Residue.phi
  congr 1; funext i; ring

theorem signal_summable {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Summable fun i : ZeroPoint => (analyticOrderNatAt riemannZeta i.val : ℂ) * Residue.phi h t i.val := by
  have hz := center_re
  have hc := mass_coeff hh zeroMult_pos mass hz
  refine Summable.of_norm_bounded (hc.mul_right (Real.exp |t|)) fun i => ?_
  have he : (analyticOrderNatAt riemannZeta i.val : ℂ) * Residue.phi h t i.val =
      coeff h Energy.center zeroMult i * exp (Energy.center i * t) := by
    unfold coeff Energy.center zeroMult Residue.phi; ring
  rw [he, norm_mul, Complex.norm_exp]
  gcongr
  rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have h1 : |(Energy.center i).re| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hz i).1, (hz i).2]
  calc (Energy.center i).re * t ≤ |(Energy.center i).re * t| := le_abs_self _
    _ = |(Energy.center i).re| * |t| := abs_mul _ _
    _ ≤ 1 * |t| := by gcongr
    _ = |t| := one_mul _

theorem signal_continuous {h : ℝ} (hh : 0 < h) : Continuous (signal h zeroMult) := by
  have hz' := center_re
  have hz : ∀ i : ZeroPoint, |(Energy.center i).re| ≤ 1 := fun i => by
    rw [abs_le]; constructor <;> linarith [(hz' i).1, (hz' i).2]
  have hc := mass_coeff hh zeroMult_pos mass hz'
  rw [continuous_iff_continuousAt]
  intro t₀
  have hon : ContinuousOn (fun t : ℝ => ∑' i, coeff h Energy.center zeroMult i * exp (Energy.center i * t))
      (Metric.ball t₀ 1) := by
    refine continuousOn_tsum (u := fun i => ‖coeff h Energy.center zeroMult i‖ * Real.exp (|t₀| + 1))
      (fun i => by fun_prop) (hc.mul_right _) fun i t ht => ?_
    beta_reduce
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have ht' : |t| ≤ |t₀| + 1 := by
      have := Metric.mem_ball.mp ht
      rw [Real.dist_eq] at this
      linarith [abs_sub_abs_le_abs_sub t t₀]
    calc (Energy.center i).re * t ≤ |(Energy.center i).re * t| := le_abs_self _
      _ = |(Energy.center i).re| * |t| := abs_mul _ _
      _ ≤ 1 * (|t₀| + 1) := by gcongr; exact hz i
      _ = |t₀| + 1 := one_mul _
  exact hon.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

/-! ### The rectangle in coordinates -/

theorem rectInt_coords (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt f ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I) =
      (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
        I • (∫ y : ℝ in c..d, f (b + y * I)) - I • (∫ y : ℝ in c..d, f (a + y * I)) := by
  have h1 : ((a : ℂ) + (c : ℂ) * I).re = a := by simp
  have h2 : ((a : ℂ) + (c : ℂ) * I).im = c := by simp
  have h3 : ((b : ℂ) + (d : ℂ) * I).re = b := by simp
  have h4 : ((b : ℂ) + (d : ℂ) * I).im = d := by simp
  rw [rectInt, h1, h2, h3, h4]

/-! ### The limit -/

/-- **The explicit formula.** For every `t`,
`discrepancy h t - signal h zeroMult t = -(2π)⁻¹ ∫ (-ζ'/ζ)(s) W_h(s - 1/2) e^{(s-1/2)t} dy`
along `s = -1/2 + iy`. -/
theorem explicit_formula {h : ℝ} (hh : 0 < h) (t : ℝ) :
    discrepancy h t - signal h zeroMult t =
      -((2 * π : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, Gt h t ((-1 / 2 : ℝ) + y * I) := by
  classical
  obtain ⟨C, hC, hH⟩ := zeta_logDeriv_heights
  choose Tt hTt using fun k : ℕ => hH ((k : ℝ) + 5)
    (by rw [abs_of_pos (by positivity)]; linarith [k.cast_nonneg (α := ℝ)])
  choose Tb hTb using fun k : ℕ => hH (-((k : ℝ) + 5))
    (by rw [abs_neg, abs_of_pos (by positivity)]; linarith [k.cast_nonneg (α := ℝ)])
  have hTt1 : ∀ k : ℕ, (k : ℝ) + 9 / 2 ≤ Tt k := fun k => by
    have := (abs_le.mp (hTt k).1).1; linarith
  have hTb1 : ∀ k : ℕ, Tb k ≤ -((k : ℝ) + 9 / 2) := fun k => by
    have := (abs_le.mp (hTb k).1).2; linarith
  have hR : ∀ k : ℕ, ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ (riemannZeta ρ = 0 ∧ ρ ≠ 1 ∧
      -1 / 2 ≤ ρ.re ∧ ρ.re ≤ 2 ∧ -(-Tb k) ≤ ρ.im ∧ ρ.im ≤ Tt k)) ∧
      rectInt (Gt h t) ((-1 / 2 : ℝ) + (-(-Tb k) : ℝ) * I) ((2 : ℝ) + Tt k * I) =
        2 * π * I * (Residue.phi h t 1 - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * Residue.phi h t ρ) :=
    fun k => zeta_rect hh t (T₁ := -Tb k) (T₂ := Tt k)
      (by linarith [hTb1 k, k.cast_nonneg (α := ℝ)])
      (by linarith [hTt1 k, k.cast_nonneg (α := ℝ)])
      (fun σ h1 h2 => by rw [neg_neg]; exact ((hTb k).2 σ h1 h2).1)
      (fun σ h1 h2 => ((hTt k).2 σ h1 h2).1)
  choose Z hZ hrect using hR
  set S : ℕ → ℂ := fun k => ∑ ρ ∈ Z k, (analyticOrderNatAt riemannZeta ρ : ℂ) * Residue.phi h t ρ
    with hSdef
  have hid : ∀ k : ℕ, (∫ x : ℝ in (-1 / 2 : ℝ)..2, Gt h t (x + Tb k * I)) -
      (∫ x : ℝ in (-1 / 2 : ℝ)..2, Gt h t (x + Tt k * I)) +
      I • (∫ y : ℝ in Tb k..Tt k, Gt h t ((2 : ℝ) + y * I)) -
      I • (∫ y : ℝ in Tb k..Tt k, Gt h t ((-1 / 2 : ℝ) + y * I)) =
        2 * π * I * (Residue.phi h t 1 - S k) := fun k => by
    have := hrect k
    rw [neg_neg, rectInt_coords] at this
    exact this
  -- the four sides
  have hbot := horiz_tendsto hh t hC Tb
    (fun k => le_abs.mpr (Or.inr (by linarith [hTb1 k])))
    (fun k σ h1 h2 => by
      have := ((hTb k).2 σ h1 h2).2
      rwa [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 5)] at this)
  have htop := horiz_tendsto hh t hC Tt
    (fun k => le_abs.mpr (Or.inl (by linarith [hTt1 k])))
    (fun k σ h1 h2 => by
      have := ((hTt k).2 σ h1 h2).2
      rwa [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 5)] at this)
  have hTbBot : Tendsto Tb atTop atBot :=
    tendsto_atBot_mono (fun k => (hTb1 k).trans (by linarith : -((k : ℝ) + 9 / 2) ≤ -(k : ℝ)))
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hTtTop : Tendsto Tt atTop atTop :=
    tendsto_atTop_mono (fun k => (by linarith [hTt1 k] : (k : ℝ) ≤ Tt k))
      tendsto_natCast_atTop_atTop
  have hright := intervalIntegral_tendsto_integral (right_integrable hh t) hTbBot hTtTop
  have hleft := intervalIntegral_tendsto_integral (left_integrable hh t) hTbBot hTtTop
  have hne : (2 * π * I : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, I_ne_zero]
  have hS1 : Tendsto S atTop (𝓝 (Residue.phi h t 1 - ((0 : ℂ) - 0 +
      I • (∫ y : ℝ, Gt h t ((2 : ℝ) + y * I)) - I • (∫ y : ℝ, Gt h t ((-1 / 2 : ℝ) + y * I))) /
        (2 * π * I))) := by
    refine (tendsto_const_nhds.sub ((((hbot.sub htop).add (hright.const_smul I)).sub
      (hleft.const_smul I)).div_const _)).congr fun k => ?_
    rw [hid k, mul_div_cancel_left₀ _ hne]
    ring
  -- the zero sums tend to the signal
  let p : ℂ → Prop := fun s => riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1
  let F : ℂ → ℂ := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℂ) * Residue.phi h t ρ
  have hT : Tendsto (fun s : Finset ZeroPoint => ∑ i ∈ s, F i.val) atTop
      (𝓝 (signal h zeroMult t)) := by
    rw [signal_eq]; exact (signal_summable hh t).hasSum
  let Sf : ℕ → Finset ZeroPoint := fun k => (Z k).subtype p
  have hSf : Tendsto Sf atTop atTop := by
    rw [tendsto_atTop]
    intro G
    rw [eventually_atTop]
    refine ⟨⌈∑ i ∈ G, |i.val.im|⌉₊, fun k hk => ?_⟩
    show G ⊆ Sf k
    intro i hi
    have hiB : |i.val.im| ≤ ∑ j ∈ G, |j.val.im| :=
      Finset.single_le_sum (f := fun j : ZeroPoint => |j.val.im|) (fun j _ => abs_nonneg _) hi
    have hBk : ∑ j ∈ G, |j.val.im| ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk)
    rw [Finset.mem_subtype, hZ k]
    refine ⟨i.property.1, i.property.2.2, by linarith [(strip i).1], by linarith [(strip i).2],
      ?_, ?_⟩
    · rw [neg_neg]; linarith [neg_abs_le i.val.im, hTb1 k]
    · linarith [le_abs_self i.val.im, hTt1 k]
  have hS2 : Tendsto S atTop (𝓝 (signal h zeroMult t)) := by
    refine (hT.comp hSf).congr fun k => ?_
    simp only [Function.comp_apply, Sf, hSdef]
    rw [Finset.sum_subtype_eq_sum_filter (f := F), Finset.filter_true_of_mem]
    intro ρ hρ
    obtain ⟨h0, h1, hre, -, -, -⟩ := (hZ k ρ).1 hρ
    refine ⟨h0, ?_, h1⟩
    rintro ⟨n, rfl⟩
    have : ((-2 * ((n : ℂ) + 1)) : ℂ).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at hre
    linarith [n.cast_nonneg (α := ℝ)]
  have huniq := tendsto_nhds_unique hS1 hS2
  rw [← huniq, right_line hh t]
  unfold discrepancy Residue.phi
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, show (1 / 2 : ℂ) * t = t / 2 by ring,
    Complex.ofReal_exp, smul_eq_mul, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **A3.4: `ContourData` for the actual zeros.** The left line gives the remainder
`O(e^{-t})`, so `discrepancy - signal` is controlled with no further hypothesis. -/
theorem contourData {h : ℝ} (hh : 0 < h) : ContourData h zeroMult := by
  obtain ⟨B, hB, hb⟩ := left_bound hh
  refine contour_of_tail hh (control_left hh zero_le_one (M := B / (2 * π)) (by positivity)
    ((continuous_discrepancy h).sub (signal_continuous hh)) fun t _ => ?_)
  rw [Pi.sub_apply, explicit_formula hh t, norm_mul, norm_neg, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  calc (2 * π)⁻¹ * ‖∫ y : ℝ, Gt h t ((-1 / 2 : ℝ) + y * I)‖
      ≤ (2 * π)⁻¹ * (B * Real.exp (-t)) := by gcongr; exact hb t
    _ = B / (2 * π) * Real.exp (-1 * t) := by rw [neg_one_mul]; ring

/-- With A1–A3 proved, the subexponential edge estimate is equivalent to RH with no other
hypothesis. -/
theorem edge_subexp_iff_rh {h : ℝ} (hh : 0 < h) :
    Subexp h (FullPowers.edge h) ↔ RiemannHypothesis :=
  FullPowers.edge_subexp_iff (contourData hh)

end Theorem11.Explicit

#print axioms Theorem11.Explicit.right_integrable
#print axioms Theorem11.Explicit.left_integrable
#print axioms Theorem11.Explicit.horiz_tendsto
#print axioms Theorem11.Explicit.left_bound
#print axioms Theorem11.Explicit.right_line
#print axioms Theorem11.Explicit.signal_continuous
#print axioms Theorem11.Explicit.explicit_formula
#print axioms Theorem11.Explicit.contourData
#print axioms Theorem11.Explicit.edge_subexp_iff_rh
