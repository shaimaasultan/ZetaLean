import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Convex

/-! A2.2: polynomial growth of ζ in vertical strips.

The trapezoid rule on `[a, a+1]` for `x ↦ x^{-s}` has error
`T a s = (a^{-s} + (a+1)^{-s})/2 - ∫_a^{a+1} x^{-s} dx`, written here in closed form.
Its size is at most `|s(s+1)| a^{-σ-2}/12`. Summing over `a = 1, 2, …` continues ζ to
`re s > -1` and gives a polynomial bound in `|im s|`. No integrals are used. -/
noncomputable section
open Set Filter Complex
open scoped Topology
namespace Theorem11.Growth

/-- Derivative of a real variable raised to a fixed complex power. -/
theorem hasDerivAt_rpowC (c : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x :=
  (Complex.hasStrictDerivAt_cpow_const (ofReal_mem_slitPlane.mpr hx)).hasDerivAt.comp_ofReal

/-- Antiderivative of `x^{-s}` for `s ≠ 1`. -/
def prim (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (1 - s) / (1 - s)

/-- Closed-form trapezoid error on `[a, a+1]`. -/
def trap (s : ℂ) (a : ℝ) : ℂ :=
  ((a : ℂ) ^ (-s) + ((a + 1 : ℝ) : ℂ) ^ (-s)) / 2 - (prim s (a + 1) - prim s a)

theorem hasDerivAt_prim {s : ℂ} (hs : s ≠ 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (prim s) ((x : ℂ) ^ (-s)) x := by
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have h := (hasDerivAt_rpowC (1 - s) hx).div_const (1 - s)
  have he : (1 : ℂ) - s - 1 = -s := by ring
  rw [he, mul_div_cancel_left₀ _ h1] at h
  exact h

/-- **Trapezoid error.** For `a ≥ 1` and `re s ≥ -2`,
`‖trap s a‖ ≤ ‖s‖ ‖s+1‖ a^{-re s - 2} / 12`. -/
theorem trap_bound {s : ℂ} (hs : s ≠ 1) (hre : -2 ≤ s.re) {a : ℝ} (ha : 1 ≤ a) :
    ‖trap s a‖ ≤ ‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2) / 12 := by
  have ha0 : 0 < a := by linarith
  set M := ‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2) with hM
  have hM0 : 0 ≤ M := by positivity
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (-s)
  let f1 : ℝ → ℂ := fun x => (-s) * (x : ℂ) ^ (-s - 1)
  let f2 : ℝ → ℂ := fun x => (-s) * ((-s - 1) * (x : ℂ) ^ (-s - 1 - 1))
  let D : ℝ → ℂ := fun x => (f a - f x) / 2 + ((x : ℂ) - a) * f1 x / 2
  let E : ℝ → ℂ := fun x => ((x : ℂ) - a) * (f a + f x) / 2 - (prim s x - prim s a)
  have hlin : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (y : ℂ) - a) 1 x := fun x =>
    ((hasDerivAt_id x).ofReal_comp).sub_const _
  have hf : ∀ x : ℝ, 0 < x → HasDerivAt f (f1 x) x := fun x hx => by
    simpa [f, f1] using hasDerivAt_rpowC (-s) hx
  have hf1 : ∀ x : ℝ, 0 < x → HasDerivAt f1 (f2 x) x := fun x hx => by
    simpa [f1, f2] using (hasDerivAt_rpowC (-s - 1) hx).const_mul (-s)
  have hD : ∀ x : ℝ, 0 < x → HasDerivAt D (((x : ℂ) - a) * f2 x / 2) x := by
    intro x hx
    have h := (((hf x hx).const_sub (f a)).div_const 2).add
      (((hlin x).mul (hf1 x hx)).div_const 2)
    convert h using 1
    ring
  have hE : ∀ x : ℝ, 0 < x → HasDerivAt E (D x) x := by
    intro x hx
    have h := (((hlin x).mul ((hf x hx).const_add (f a))).div_const 2).sub
      ((hasDerivAt_prim hs hx).sub_const (prim s a))
    convert h using 1
    simp only [D, f]
    ring
  -- the second derivative is bounded by `M` on `[a, ∞)`
  have hf2 : ∀ x : ℝ, a ≤ x → ‖f2 x‖ ≤ M := by
    intro x hx
    have hx0 : 0 < x := by linarith
    simp only [f2, norm_mul, norm_neg]
    rw [norm_cpow_eq_rpow_re_of_pos hx0]
    have h1 : ‖-s - 1‖ = ‖s + 1‖ := by rw [← norm_neg]; ring_nf
    have h2 : (-s - 1 - 1).re = -s.re - 2 := by simp; ring
    rw [h1, h2]
    have hx' : x ^ (-s.re - 2) ≤ a ^ (-s.re - 2) :=
      Real.rpow_le_rpow_of_nonpos ha0 hx (by linarith)
    have hp : 0 ≤ ‖s‖ * ‖s + 1‖ := by positivity
    calc ‖s‖ * (‖s + 1‖ * x ^ (-s.re - 2)) = (‖s‖ * ‖s + 1‖) * x ^ (-s.re - 2) := by ring
      _ ≤ (‖s‖ * ‖s + 1‖) * a ^ (-s.re - 2) := mul_le_mul_of_nonneg_left hx' hp
  have hab : a ≤ a + 1 := by linarith
  -- `‖D x‖ ≤ M (x-a)^2 / 4`
  have hDb : ∀ x ∈ Icc a (a + 1), ‖D x‖ ≤ M * (x - a) ^ 2 / 4 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f' := fun x => ((x : ℂ) - a) * f2 x / 2) (B := fun x => M * (x - a) ^ 2 / 4)
      (B' := fun x => M * (x - a) / 2) ?_ ?_ ?_ ?_ ?_
    · exact fun x hx => (hD x (by linarith [hx.1])).continuousAt.continuousWithinAt
    · exact fun x hx => (hD x (by linarith [hx.1])).hasDerivWithinAt
    · simp [D]
    · intro x
      have := ((((hasDerivAt_id x).sub_const a).pow 2).const_mul M).div_const 4
      convert this using 1
      simp; ring
    · intro x hx
      have hxa : 0 ≤ x - a := by linarith [hx.1]
      have hn : ‖((x : ℂ) - a)‖ = x - a := by
        rw [show ((x : ℂ) - a) = ((x - a : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hxa]
      rw [norm_div, norm_mul, hn, Complex.norm_ofNat]
      have := hf2 x hx.1
      nlinarith
  -- `‖E x‖ ≤ M (x-a)^3 / 12`
  have hEb : ∀ x ∈ Icc a (a + 1), ‖E x‖ ≤ M * (x - a) ^ 3 / 12 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := D)
      (B := fun x => M * (x - a) ^ 3 / 12) (B' := fun x => M * (x - a) ^ 2 / 4) ?_ ?_ ?_ ?_ ?_
    · exact fun x hx => (hE x (by linarith [hx.1])).continuousAt.continuousWithinAt
    · exact fun x hx => (hE x (by linarith [hx.1])).hasDerivWithinAt
    · simp [E]
    · intro x
      have := ((((hasDerivAt_id x).sub_const a).pow 3).const_mul M).div_const 12
      convert this using 1
      simp; ring
    · intro x hx
      exact hDb x (Ico_subset_Icc_self hx)
  have h := hEb (a + 1) ⟨hab, le_refl _⟩
  have htE : trap s a = E (a + 1) := by
    simp only [trap, E, f]
    push_cast
    ring
  rw [htE]
  simpa using h

/-! ### The series identity for `re s > 1` -/

theorem summable_shift_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-p)) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  refine h.congr fun n => ?_
  push_cast
  rw [Real.rpow_neg (by positivity)]

/-- The trapezoid errors are summable once `re s > -1`, with an explicit bound. -/
theorem trap_le {s : ℂ} (hs : s ≠ 1) (hre : -2 ≤ s.re) (n : ℕ) :
    ‖trap s ((n : ℝ) + 1)‖ ≤ ‖s‖ * ‖s + 1‖ * ((n : ℝ) + 1) ^ (-s.re - 2) / 12 :=
  trap_bound hs hre (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])

theorem trap_summable {s : ℂ} (hs : s ≠ 1) (hre : -1 < s.re) :
    Summable (fun n : ℕ => trap s ((n : ℝ) + 1)) := by
  refine Summable.of_norm_bounded ?_ (trap_le hs (by linarith))
  have h := (summable_shift_rpow (p := s.re + 2) (by linarith)).mul_left (‖s‖ * ‖s + 1‖ / 12)
  refine h.congr fun n => ?_
  rw [neg_add']
  ring

theorem prim_tendsto {s : ℂ} (hre : 1 < s.re) :
    Tendsto (fun n : ℕ => prim s ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-(s.re - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h := hpow.div_const ‖1 - s‖
  rw [zero_div] at h
  refine squeeze_zero_norm (fun n => le_of_eq ?_) h
  rw [prim, norm_div, norm_cpow_eq_rpow_re_of_pos (by positivity)]
  congr 2
  simp

/-- **Continuation formula** for `re s > 1`. -/
theorem zeta_trap {s : ℂ} (hre : 1 < s.re) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 + ∑' n : ℕ, trap s ((n : ℝ) + 1) := by
  have hs : s ≠ 1 := by rintro rfl; simp at hre
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  let u : ℕ → ℂ := fun n => (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)
  have hu : riemannZeta s = ∑' n, u n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
    congr 1
    funext n
    simp only [u, cpow_neg, one_div]
    push_cast
    rfl
  have hus : Summable u := by
    refine Summable.of_norm_bounded (summable_shift_rpow hre) fun n => ?_
    simp only [u]
    rw [norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  have hu0 : u 0 = 1 := by simp [u]
  -- telescoping part
  let g : ℕ → ℂ := fun n => prim s ((n : ℝ) + 1)
  have hts := trap_summable hs (by linarith)
  have hpair : Summable (fun n => (u n + u (n + 1)) / 2) :=
    (hus.add ((summable_nat_add_iff 1).mpr hus)).div_const 2
  have hdiff : Summable (fun n => g (n + 1) - g n) := by
    refine (hpair.sub hts).congr fun n => ?_
    simp only [trap, g, u]
    push_cast
    ring_nf
  have htel : ∑' n, (g (n + 1) - g n) = - g 0 := by
    have hlim := hdiff.tendsto_sum_tsum_nat
    have hlim' : Tendsto (fun N => ∑ i ∈ Finset.range N, (g (i + 1) - g i)) atTop
        (𝓝 (0 - g 0)) := by
      simp only [Finset.sum_range_sub]
      exact (prim_tendsto hre).sub_const _
    rw [zero_sub] at hlim'
    exact tendsto_nhds_unique hlim hlim'
  have hg0 : g 0 = 1 / (1 - s) := by simp [g, prim]
  have hsplit : ∑' n : ℕ, trap s ((n : ℝ) + 1) =
      ∑' n, (u n + u (n + 1)) / 2 - ∑' n, (g (n + 1) - g n) := by
    rw [← hpair.tsum_sub hdiff]
    congr 1
    funext n
    simp only [trap, g, u]
    push_cast
    ring_nf
  have hpairv : ∑' n, (u n + u (n + 1)) / 2 = riemannZeta s - 1 / 2 := by
    rw [tsum_div_const, hus.tsum_add ((summable_nat_add_iff 1).mpr hus), hu,
      hus.tsum_eq_zero_add, hu0]
    ring
  rw [hsplit, hpairv, htel, hg0, show (1 : ℂ) / (1 - s) = -(1 / (s - 1)) by
    rw [← neg_sub, div_neg]]
  ring

/-! ### Analytic continuation to `re s > -1` off the real axis -/

/-- The continued function. -/
def zetaTrap (s : ℂ) : ℂ := 1 / (s - 1) + 1 / 2 + ∑' n : ℕ, trap s ((n : ℝ) + 1)

theorem trap_differentiableAt {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w => trap w a) s := by
  have hc : ∀ c : ℝ, 0 < c → ∀ g : ℂ → ℂ, DifferentiableAt ℂ g s →
      DifferentiableAt ℂ (fun w => (c : ℂ) ^ g w) s := fun c hc g hg =>
    hg.const_cpow (Or.inl (by exact_mod_cast hc.ne'))
  have hn : DifferentiableAt ℂ (fun w : ℂ => -w) s := differentiableAt_id.neg
  have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 - w) s :=
    (differentiableAt_const _).sub differentiableAt_id
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have ha1 : (0 : ℝ) < a + 1 := by linarith
  unfold trap prim
  exact (((hc a ha _ hn).add (hc (a + 1) ha1 _ hn)).div_const 2).sub
    (((hc (a + 1) ha1 _ h1).div h1 h1s).sub ((hc a ha _ h1).div h1 h1s))

theorem zetaTrap_differentiableAt {s₀ : ℂ} (hre : -1 < s₀.re) (hs₀ : s₀ ≠ 1) :
    DifferentiableAt ℂ zetaTrap s₀ := by
  set δ := (s₀.re + 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hd1 : 0 < ‖s₀ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs₀)
  set r := min (min δ 1) (‖s₀ - 1‖ / 2) with hr
  have hr0 : 0 < r := lt_min (lt_min hδ0 one_pos) (by linarith)
  have hrδ : r ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrd : r ≤ ‖s₀ - 1‖ / 2 := min_le_right _ _
  set R := ‖s₀‖ + 1 with hRdef
  have hV : ∀ s ∈ Metric.ball s₀ r, -1 + δ ≤ s.re ∧ ‖s‖ ≤ R ∧ s ≠ 1 := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm] at hs
    refine ⟨?_, ?_, ?_⟩
    · have := (abs_re_le_norm (s - s₀)).trans hs.le
      rw [sub_re] at this
      have := neg_abs_le (s.re - s₀.re)
      rw [hδ] at hrδ ⊢
      linarith
    · have h1 := norm_le_norm_add_norm_sub' s s₀
      have h2 : ‖s₀ - s‖ < r := by rw [norm_sub_rev]; exact hs
      rw [hRdef]
      linarith
    · rintro rfl
      rw [norm_sub_rev] at hs
      linarith
  let u : ℕ → ℝ := fun n => R * (R + 1) * ((n : ℝ) + 1) ^ (-(1 + δ)) / 12
  have hu : Summable u := by
    have := (summable_shift_rpow (p := 1 + δ) (by linarith)).mul_left (R * (R + 1) / 12)
    refine this.congr fun n => ?_
    simp only [u]
    ring
  have hbound : ∀ (n : ℕ) (s : ℂ), s ∈ Metric.ball s₀ r → ‖trap s ((n : ℝ) + 1)‖ ≤ u n := by
    intro n s hs
    obtain ⟨hre', hR, hs1⟩ := hV s hs
    refine (trap_le hs1 (by linarith) n).trans ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have hp : ((n : ℝ) + 1) ^ (-s.re - 2) ≤ ((n : ℝ) + 1) ^ (-(1 + δ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hs1' : ‖s + 1‖ ≤ R + 1 := (norm_add_le _ _).trans (by simp [hR])
    have hpos : 0 ≤ ((n : ℝ) + 1) ^ (-s.re - 2) := by positivity
    simp only [u]
    gcongr
  have hdiff : DifferentiableOn ℂ (fun w => ∑' n : ℕ, trap w ((n : ℝ) + 1)) (Metric.ball s₀ r) :=
    differentiableOn_tsum_of_summable_norm hu
      (fun n s hs => (trap_differentiableAt (by positivity) (hV s hs).2.2).differentiableWithinAt)
      Metric.isOpen_ball hbound
  have ht := hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))
  have hp : DifferentiableAt ℂ (fun w : ℂ => 1 / (w - 1)) s₀ :=
    (differentiableAt_const _).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr hs₀)
  exact (hp.add_const _).add ht

/-- Equality with ζ on any open convex region of `re s > -1` that avoids `1` and meets
`re s > 1`. -/
theorem zeta_eqOn {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    (hsub : ∀ s ∈ U, -1 < s.re ∧ s ≠ 1) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hz₀' : 1 < z₀.re) :
    EqOn riemannZeta zetaTrap U := by
  have hζ : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (differentiableAt_riemannZeta (hsub s hs).2).differentiableWithinAt) hU
  have hZ : AnalyticOnNhd ℂ zetaTrap U :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (zetaTrap_differentiableAt (hsub s hs).1 (hsub s hs).2).differentiableWithinAt)
      hU
  have hev : riemannZeta =ᶠ[𝓝 z₀] zetaTrap :=
    Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀')
      (fun s hs => zeta_trap hs)
  exact hζ.eqOn_of_preconnected_of_eventuallyEq hZ hc.isPreconnected hz₀ hev

theorem zeta_eq_zetaTrap {s : ℂ} (hre : -1 < s.re) (him : 1 / 2 < |s.im|) :
    riemannZeta s = zetaTrap s := by
  rcases lt_abs.mp him with h | h
  · refine zeta_eqOn (U := {w : ℂ | -1 < w.re} ∩ {w : ℂ | 1 / 2 < w.im})
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im))
      ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)) ?_
      (z₀ := 2 + I) ?_ ?_ ⟨hre, h⟩
    · intro w hw
      refine ⟨hw.1, ?_⟩
      rintro rfl
      have := hw.2
      simp at this
      linarith
    · constructor <;> simp <;> norm_num
    · simp
  · refine zeta_eqOn (U := {w : ℂ | -1 < w.re} ∩ {w : ℂ | w.im < -(1 / 2)})
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_im continuous_const))
      ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_lt _)) ?_
      (z₀ := 2 - I) ?_ ?_ ⟨hre, show s.im < -(1 / 2) by linarith⟩
    · intro w hw
      refine ⟨hw.1, ?_⟩
      rintro rfl
      have := hw.2
      simp at this
      linarith
    · constructor <;> simp <;> norm_num
    · simp

/-! ### A2.2. Polynomial growth -/

/-- **A2.2.** For every `δ > 0` there is `C` with `‖ζ(s)‖ ≤ C (1 + |im s|)^2` whenever
`-1 + δ ≤ re s ≤ 3` and `|im s| ≥ 1`. -/
theorem zeta_growth {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 + δ ≤ s.re → s.re ≤ 3 → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ 2 := by
  set S := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + δ)) with hSdef
  have hS : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 + δ))) :=
    summable_shift_rpow (by linarith)
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨3 / 2 + 2 * S, by positivity, fun s hlo hhi him => ?_⟩
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at him
    linarith
  set T := 1 + |s.im| with hT
  have hT1 : 1 ≤ T := by rw [hT]; linarith [abs_nonneg s.im]
  rw [zeta_eq_zetaTrap (by linarith) (by linarith), zetaTrap]
  -- the pole term
  have hpole : ‖1 / (s - 1)‖ ≤ 1 := by
    have h : 1 ≤ ‖s - 1‖ := by
      have := abs_im_le_norm (s - 1)
      simp only [sub_im, one_im, sub_zero] at this
      linarith
    rw [norm_div, norm_one]
    exact (div_le_one (by linarith)).mpr h
  -- the size of `s` and `s + 1`
  have hns : ‖s‖ ≤ 4 * T := by
    have := norm_le_abs_re_add_abs_im s
    have hre : |s.re| ≤ 3 := abs_le.mpr ⟨by linarith, hhi⟩
    rw [hT]
    linarith
  have hns1 : ‖s + 1‖ ≤ 4 * T := by
    have := norm_add_le s 1
    rw [norm_one] at this
    have := norm_le_abs_re_add_abs_im s
    have hre : |s.re| ≤ 3 := abs_le.mpr ⟨by linarith, hhi⟩
    rw [hT]
    linarith
  -- the series
  have hser : ‖∑' n : ℕ, trap s ((n : ℝ) + 1)‖ ≤ 16 * T ^ 2 / 12 * S := by
    have hsum : HasSum (fun n : ℕ => 16 * T ^ 2 / 12 * ((n : ℝ) + 1) ^ (-(1 + δ)))
        (16 * T ^ 2 / 12 * S) := hS.hasSum.mul_left _
    refine tsum_of_norm_bounded hsum fun n => ?_
    refine (trap_le hs1 (by linarith) n).trans ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have hp : ((n : ℝ) + 1) ^ (-s.re - 2) ≤ ((n : ℝ) + 1) ^ (-(1 + δ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hprod : ‖s‖ * ‖s + 1‖ ≤ 16 * T ^ 2 := by
      have := mul_le_mul hns hns1 (norm_nonneg _) (by linarith)
      nlinarith
    have hq : 0 ≤ ((n : ℝ) + 1) ^ (-s.re - 2) := by positivity
    calc ‖s‖ * ‖s + 1‖ * ((n : ℝ) + 1) ^ (-s.re - 2) / 12
        ≤ 16 * T ^ 2 * ((n : ℝ) + 1) ^ (-(1 + δ)) / 12 := by gcongr
      _ = 16 * T ^ 2 / 12 * ((n : ℝ) + 1) ^ (-(1 + δ)) := by ring
  have htri : ‖1 / (s - 1) + 1 / 2 + ∑' n : ℕ, trap s ((n : ℝ) + 1)‖ ≤
      ‖1 / (s - 1)‖ + ‖(1 / 2 : ℂ)‖ + ‖∑' n : ℕ, trap s ((n : ℝ) + 1)‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hT2 : 1 ≤ T ^ 2 := by nlinarith
  calc _ ≤ ‖1 / (s - 1)‖ + ‖(1 / 2 : ℂ)‖ + ‖∑' n : ℕ, trap s ((n : ℝ) + 1)‖ := htri
    _ ≤ 1 + 1 / 2 + 16 * T ^ 2 / 12 * S := by rw [hhalf]; linarith
    _ ≤ (3 / 2 + 2 * S) * T ^ 2 := by nlinarith

/-- **A2.2** on the range used for Jensen's formula: `-3/4 ≤ re s ≤ 3`, `|im s| ≥ 1`. -/
theorem zeta_growth_strip : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -3 / 4 ≤ s.re → s.re ≤ 3 → 1 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ 2 := by
  obtain ⟨C, hC, h⟩ := zeta_growth (δ := 1 / 4) (by norm_num)
  exact ⟨C, hC, fun s h1 h2 h3 => h s (by linarith) h2 h3⟩

end Theorem11.Growth

#print axioms Theorem11.Growth.trap_bound
#print axioms Theorem11.Growth.zeta_trap
#print axioms Theorem11.Growth.zeta_eq_zetaTrap
#print axioms Theorem11.Growth.zeta_growth
#print axioms Theorem11.Growth.zeta_growth_strip
