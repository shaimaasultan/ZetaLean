import ZetaLogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity

/-! A3.3: the residue theorem on a rectangle for `-ζ'/ζ · W_h · e^{zt}`.

Mathlib has Cauchy's theorem for rectangles but no residue calculus. We compute
`∮ dz/(z - a) = 2πi` on the boundary of a rectangle directly from branches of `log`, subtract
principal parts, and apply Cauchy's theorem to what is left. -/
noncomputable section
open Set Filter Complex Metric intervalIntegral
open scoped Topology Real Interval
namespace Theorem11.Residue

open Theorem11.Energy Theorem11.Zeros Theorem11.LogDeriv

/-- The boundary integral of `f` around the rectangle with corners `z` (lower left) and `w`
(upper right), in the form of Mathlib's `integral_boundary_rect_eq_zero_of_differentiableOn`. -/
def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

/-- Fundamental theorem of calculus for `(p y - a)⁻¹ · p'` along a path with primitive `F`. -/
theorem path_integral {F : ℂ → ℂ} {p : ℝ → ℂ} {v : ℂ} {a : ℂ} {y₀ y₁ : ℝ}
    (hp : ∀ y, HasDerivAt p v y) (hpc : Continuous p)
    (hF : ∀ y ∈ uIcc y₀ y₁, HasDerivAt F (p y - a)⁻¹ (p y))
    (hne : ∀ y ∈ uIcc y₀ y₁, p y ≠ a) :
    ∫ y in y₀..y₁, (p y - a)⁻¹ * v = F (p y₁) - F (p y₀) := by
  have hderiv : ∀ y ∈ uIcc y₀ y₁, HasDerivAt (F ∘ p) ((p y - a)⁻¹ * v) y :=
    fun y hy => (hF y hy).comp y (hp y)
  refine integral_eq_sub_of_hasDerivAt hderiv ?_
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.mul ?_ continuousOn_const
  exact ContinuousOn.inv₀ (hpc.continuousOn.sub continuousOn_const)
    fun y hy => sub_ne_zero.mpr (hne y hy)

theorem hasDerivAt_log_sub {a w : ℂ} (hw : w - a ∈ slitPlane) :
    HasDerivAt (fun s => log (s - a)) (w - a)⁻¹ w := by
  simpa using (hasDerivAt_log hw).comp w ((hasDerivAt_id w).sub_const a)

theorem hasDerivAt_log_neg_sub {a w : ℂ} (hw : -(w - a) ∈ slitPlane) :
    HasDerivAt (fun s => log (-(s - a))) (w - a)⁻¹ w := by
  have h := (hasDerivAt_log hw).comp w (((hasDerivAt_id w).sub_const a).neg)
  convert h using 1
  have : w - a ≠ 0 := by
    intro h0; rw [h0, neg_zero] at hw; exact slitPlane_ne_zero hw rfl
  rw [inv_neg]; ring

/-- `log w - log (-w) = iπ` in the upper half-plane. -/
theorem log_sub_log_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) : log w - log (-w) = π * I := by
  rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hw]
  push_cast; ring

/-- `log (-w) - log w = iπ` in the lower half-plane. -/
theorem log_neg_sub_log_of_im_neg {w : ℂ} (hw : w.im < 0) : log (-w) - log w = π * I := by
  rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hw]
  push_cast; ring

/-- **`∮ dz/(z - a) = 2πi`** around a rectangle containing `a` in its interior. -/
theorem rectInt_inv {z w a : ℂ} (h1 : z.re < a.re) (h2 : a.re < w.re) (h3 : z.im < a.im)
    (h4 : a.im < w.im) : rectInt (fun s => (s - a)⁻¹) z w = 2 * π * I := by
  unfold rectInt
  have hx : ∀ c : ℝ, ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ) + c * I) 1 x := fun c x => by
    simpa using ((hasDerivAt_id x).ofReal_comp).add_const ((c : ℂ) * I)
  have hy : ∀ c : ℝ, ∀ y : ℝ, HasDerivAt (fun y : ℝ => (c : ℂ) + y * I) I y := fun c y => by
    simpa using (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (c : ℂ)
  -- bottom side: `Im (s - a) < 0`
  have hB : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - a)⁻¹ =
      log (w.re + z.im * I - a) - log (z.re + z.im * I - a) := by
    have := path_integral (F := fun s => log (s - a)) (a := a) (y₀ := z.re) (y₁ := w.re)
      (hx z.im) (by fun_prop)
      (fun x _ => hasDerivAt_log_sub (Or.inr (by simp; linarith)))
      (fun x _ h => by have := congrArg Complex.im h; simp at this; linarith)
    simpa using this
  -- top side: `Im (s - a) > 0`
  have hT : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - a)⁻¹ =
      log (w.re + w.im * I - a) - log (z.re + w.im * I - a) := by
    have := path_integral (F := fun s => log (s - a)) (a := a) (y₀ := z.re) (y₁ := w.re)
      (hx w.im) (by fun_prop)
      (fun x _ => hasDerivAt_log_sub (Or.inr (by simp; linarith)))
      (fun x _ h => by have := congrArg Complex.im h; simp at this; linarith)
    simpa using this
  -- right side: `Re (s - a) > 0`
  have hR : I • ∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + y * I - a)⁻¹ =
      log (w.re + w.im * I - a) - log (w.re + z.im * I - a) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    have := path_integral (F := fun s => log (s - a)) (a := a) (y₀ := z.im) (y₁ := w.im)
      (hy w.re) (by fun_prop)
      (fun y _ => hasDerivAt_log_sub (Or.inl (by simp; linarith)))
      (fun y _ h => by have := congrArg Complex.re h; simp at this; linarith)
    rw [← this]
    congr 1; funext y; ring
  -- left side: `Re (s - a) < 0`, primitive `log (-(s - a))`
  have hL : I • ∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + y * I - a)⁻¹ =
      log (-(z.re + w.im * I - a)) - log (-(z.re + z.im * I - a)) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    have := path_integral (F := fun s => log (-(s - a))) (a := a) (y₀ := z.im) (y₁ := w.im)
      (hy z.re) (by fun_prop)
      (fun y _ => hasDerivAt_log_neg_sub (Or.inl (by simp; linarith)))
      (fun y _ h => by have := congrArg Complex.re h; simp at this; linarith)
    rw [← this]
    congr 1; funext y; ring
  rw [hB, hT, hR, hL]
  have e1 := log_sub_log_neg_of_im_pos (w := (z.re : ℂ) + w.im * I - a) (by simp; linarith)
  have e2 := log_neg_sub_log_of_im_neg (w := (z.re : ℂ) + z.im * I - a) (by simp; linarith)
  linear_combination e1 + e2

/-! ### Linearity of the boundary integral and the residue lemma -/

/-- The boundary of the rectangle. -/
def bd (z w : ℂ) : Set ℂ :=
  {s | s ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]] ∧
    (s.re = z.re ∨ s.re = w.re ∨ s.im = z.im ∨ s.im = w.im)}

theorem bd_sub_rect (z w : ℂ) : bd z w ⊆ [[z.re, w.re]] ×ℂ [[z.im, w.im]] := fun _ h => h.1

theorem mem_bd_horiz {z w : ℂ} {x c : ℝ} (hx : x ∈ uIcc z.re w.re) (hc : c = z.im ∨ c = w.im) :
    (x : ℂ) + c * I ∈ bd z w := by
  refine ⟨⟨by simpa using hx, ?_⟩, ?_⟩
  · show ((x : ℂ) + c * I).im ∈ uIcc z.im w.im
    rw [show ((x : ℂ) + c * I).im = c by simp]
    rcases hc with rfl | rfl
    · exact left_mem_uIcc
    · exact right_mem_uIcc
  · right; right
    simpa using hc

theorem mem_bd_vert {z w : ℂ} {y c : ℝ} (hy : y ∈ uIcc z.im w.im) (hc : c = z.re ∨ c = w.re) :
    (c : ℂ) + y * I ∈ bd z w := by
  refine ⟨⟨?_, by simpa using hy⟩, ?_⟩
  · show ((c : ℂ) + y * I).re ∈ uIcc z.re w.re
    rw [show ((c : ℂ) + y * I).re = c by simp]
    rcases hc with rfl | rfl
    · exact left_mem_uIcc
    · exact right_mem_uIcc
  · rcases hc with h | h
    · left; simp [h]
    · right; left; simp [h]

/-- Integrability along the four sides. -/
def RectIntegrable (f : ℂ → ℂ) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) MeasureTheory.volume z.re w.re ∧
  IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) MeasureTheory.volume z.re w.re ∧
  IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) MeasureTheory.volume z.im w.im ∧
  IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) MeasureTheory.volume z.im w.im

theorem rectIntegrable_of_continuousOn {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (bd z w)) :
    RectIntegrable f z w := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_
  · exact hf.comp (by fun_prop) fun x hx => mem_bd_horiz hx (Or.inl rfl)
  · exact hf.comp (by fun_prop) fun x hx => mem_bd_horiz hx (Or.inr rfl)
  · exact hf.comp (by fun_prop) fun y hy => mem_bd_vert hy (Or.inr rfl)
  · exact hf.comp (by fun_prop) fun y hy => mem_bd_vert hy (Or.inl rfl)

theorem rectInt_congr {f g : ℂ → ℂ} {z w : ℂ} (h : ∀ s ∈ bd z w, f s = g s) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  rw [integral_congr fun x hx => h _ (mem_bd_horiz hx (Or.inl rfl)),
    integral_congr fun x hx => h _ (mem_bd_horiz hx (Or.inr rfl)),
    integral_congr fun y hy => h _ (mem_bd_vert hy (Or.inr rfl)),
    integral_congr fun y hy => h _ (mem_bd_vert hy (Or.inl rfl))]

theorem rectInt_add {f g : ℂ → ℂ} {z w : ℂ} (hf : RectIntegrable f z w)
    (hg : RectIntegrable g z w) :
    rectInt (fun s => f s + g s) z w = rectInt f z w + rectInt g z w := by
  unfold rectInt
  rw [integral_add hf.1 hg.1, integral_add hf.2.1 hg.2.1, integral_add hf.2.2.1 hg.2.2.1,
    integral_add hf.2.2.2 hg.2.2.2]
  simp only [smul_eq_mul]
  ring

theorem rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectInt (fun s => c * f s) z w = c * rectInt f z w := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

theorem RectIntegrable.add {f g : ℂ → ℂ} {z w : ℂ} (hf : RectIntegrable f z w)
    (hg : RectIntegrable g z w) : RectIntegrable (fun s => f s + g s) z w :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

theorem RectIntegrable.const_mul {f : ℂ → ℂ} {z w : ℂ} (hf : RectIntegrable f z w) (c : ℂ) :
    RectIntegrable (fun s => c * f s) z w :=
  ⟨hf.1.const_mul c, hf.2.1.const_mul c, hf.2.2.1.const_mul c, hf.2.2.2.const_mul c⟩

theorem rectInt_sum {ι : Type*} (A : Finset ι) (f : ι → ℂ → ℂ) {z w : ℂ}
    (hf : ∀ i ∈ A, RectIntegrable (f i) z w) :
    rectInt (fun s => ∑ i ∈ A, f i s) z w = ∑ i ∈ A, rectInt (f i) z w := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp [rectInt]
  | insert a A ha IH =>
    have hA : ∀ i ∈ A, RectIntegrable (f i) z w := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsumI : RectIntegrable (fun s => ∑ i ∈ A, f i s) z w := by
      clear IH ha
      induction A using Finset.induction_on with
      | empty =>
        refine rectIntegrable_of_continuousOn ?_
        simp only [Finset.sum_empty]; exact continuousOn_const
      | insert b B hb IH2 =>
        simp only [Finset.sum_insert hb]
        exact (hA b (Finset.mem_insert_self b B)).add
          (IH2 (fun i hi => hf i (by
            rcases Finset.mem_insert.mp hi with h | h
            · exact Finset.mem_insert.mpr (Or.inl h)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
            fun i hi => hA i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    rw [rectInt_add (hf a (Finset.mem_insert_self a A)) hsumI, IH hA]

/-- **Residue lemma for a rectangle.** If on the boundary `G = H + ∑ c_a/(s - a)` with `H`
holomorphic on the closed rectangle and each `a` inside, then `∮ G = 2πi ∑ c_a`. -/
theorem rect_residue {G H : ℂ → ℂ} {z w : ℂ} (A : Finset ℂ) (c : ℂ → ℂ)
    (hA : ∀ a ∈ A, z.re < a.re ∧ a.re < w.re ∧ z.im < a.im ∧ a.im < w.im)
    (hH : DifferentiableOn ℂ H ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hG : ∀ s ∈ bd z w, G s = H s + ∑ a ∈ A, c a * (s - a)⁻¹) :
    rectInt G z w = 2 * π * I * ∑ a ∈ A, c a := by
  have hnot : ∀ a ∈ A, ∀ s ∈ bd z w, s ≠ a := by
    rintro a ha s ⟨-, hs⟩ he
    rw [he] at hs
    obtain ⟨h1, h2, h3, h4⟩ := hA a ha
    rcases hs with h | h | h | h <;> linarith
  have hint : ∀ a ∈ A, RectIntegrable (fun s => c a * (s - a)⁻¹) z w := by
    intro a ha
    refine rectIntegrable_of_continuousOn ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun s hs => sub_ne_zero.mpr (hnot a ha s hs))
  have hHI : RectIntegrable H z w :=
    rectIntegrable_of_continuousOn (hH.continuousOn.mono (bd_sub_rect z w))
  rw [rectInt_congr hG, rectInt_add hHI ?_, rectInt_sum A _ hint]
  · rw [show rectInt H z w = 0 from integral_boundary_rect_eq_zero_of_differentiableOn H z w hH,
      zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hA a ha
    rw [rectInt_const_mul, rectInt_inv h1 h2 h3 h4]
    ring
  · clear hG
    induction A using Finset.induction_on with
    | empty =>
      refine rectIntegrable_of_continuousOn ?_
      simp only [Finset.sum_empty]; exact continuousOn_const
    | insert b B hb IH =>
      simp only [Finset.sum_insert hb]
      exact (hint b (Finset.mem_insert_self b B)).add
        (IH (fun a ha => hA a (Finset.mem_insert_of_mem ha))
          (fun a ha => hnot a (Finset.mem_insert_of_mem ha))
          (fun a ha => hint a (Finset.mem_insert_of_mem ha)))

/-! ### Entire functions: `(s - 1) ζ(s)` and `W_h` -/

open Theorem11.Energy

/-- `(s - 1) ζ(s)`, with its limit `1` at `s = 1`. -/
def zetaE : ℂ → ℂ := Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1

theorem zetaE_one : zetaE 1 = 1 := by simp [zetaE]

theorem zetaE_eq {s : ℂ} (hs : s ≠ 1) : zetaE s = (s - 1) * riemannZeta s := by
  simp [zetaE, Function.update_of_ne hs]

theorem zetaE_eventuallyEq {s : ℂ} (hs : s ≠ 1) :
    zetaE =ᶠ[𝓝 s] fun u => (u - 1) * riemannZeta u := by
  filter_upwards [eventually_ne_nhds hs] with u hu
  exact zetaE_eq hu

theorem zetaE_analyticAt (s : ℂ) : AnalyticAt ℂ zetaE s := by
  have hd : ∀ u : ℂ, u ≠ 1 → DifferentiableAt ℂ zetaE u := fun u hu =>
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hu)).congr_of_eventuallyEq
      (zetaE_eventuallyEq hu)
  by_cases hs : s = 1
  · subst hs
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact hd u hu
    · exact continuousAt_update_same.mpr riemannZeta_residue_one
  · exact DifferentiableOn.analyticAt (s := {1}ᶜ) (fun u hu => (hd u hu).differentiableWithinAt)
      (isOpen_compl_singleton.mem_nhds hs)

theorem zetaE_eq_zero_iff {s : ℂ} : zetaE s = 0 ↔ riemannZeta s = 0 ∧ s ≠ 1 := by
  by_cases hs : s = 1
  · subst hs; simp [zetaE_one]
  · rw [zetaE_eq hs, mul_eq_zero, sub_eq_zero]
    tauto

/-- Away from `1`, `zetaE` and ζ vanish to the same order. -/
theorem zetaE_order {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt zetaE s = analyticOrderAt riemannZeta s := by
  have hz : AnalyticAt ℂ riemannZeta s := zeta_analyticOnNhd s hs
  have hl : AnalyticAt ℂ (fun u : ℂ => u - 1) s := analyticAt_id.sub analyticAt_const
  rw [analyticOrderAt_congr (zetaE_eventuallyEq hs)]
  rw [show (fun u : ℂ => (u - 1) * riemannZeta u) = (fun u : ℂ => u - 1) * riemannZeta from rfl,
    analyticOrderAt_mul hl hz,
    (analyticOrderAt_eq_zero (f := fun u : ℂ => u - 1)).mpr
      (Or.inr (show s - 1 ≠ 0 from sub_ne_zero.mpr hs)), zero_add]

/-- `W_h(z) = (dslope sinh 0 (hz/2))²`. -/
theorem weight_eq_dslope {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    weight h z = dslope Complex.sinh 0 ((h : ℂ) * z / 2) ^ 2 := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  unfold weight
  split_ifs with hz
  · subst hz
    simp [dslope_same, (Complex.hasDerivAt_sinh 0).deriv]
  · have hx : (h : ℂ) * z / 2 ≠ 0 := by simp [hh0, hz]
    rw [dslope_of_ne _ hx, slope_def_field]
    simp

theorem weight_differentiable {h : ℝ} (hh : h ≠ 0) : Differentiable ℂ (weight h) := by
  have hd : Differentiable ℂ (dslope Complex.sinh 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
    exact Complex.differentiable_sinh.differentiableOn
  have : weight h = fun z => dslope Complex.sinh 0 ((h : ℂ) * z / 2) ^ 2 :=
    funext (weight_eq_dslope hh)
  rw [this]
  exact fun z => ((hd _).comp z (by fun_prop)).pow 2

/-- The entire factor `φ_t(s) = W_h(s - 1/2) e^{(s - 1/2) t}`. -/
def phi (h t : ℝ) (s : ℂ) : ℂ := weight h (s - 1 / 2) * exp ((s - 1 / 2) * t)

theorem phi_differentiable {h : ℝ} (hh : h ≠ 0) (t : ℝ) : Differentiable ℂ (phi h t) := by
  have hw := weight_differentiable hh
  have h1 : Differentiable ℂ fun s : ℂ => weight h (s - 1 / 2) :=
    hw.comp (differentiable_id.sub_const _)
  unfold phi
  exact h1.mul (by fun_prop)

theorem dslope_phi_differentiable {h : ℝ} (hh : h ≠ 0) (t : ℝ) (a : ℂ) :
    Differentiable ℂ (dslope (phi h t) a) := by
  rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
  exact (phi_differentiable hh t).differentiableOn

theorem zetaE_order_ne_top (s : ℂ) : analyticOrderAt zetaE s ≠ ⊤ := by
  by_cases hs : s = 1
  · subst hs
    rw [analyticOrderAt_eq_zero.mpr (Or.inr (by rw [zetaE_one]; exact one_ne_zero))]
    exact ENat.zero_ne_top
  · rw [zetaE_order hs]; exact zeta_order_ne_top hs

theorem zetaE_orderNat {s : ℂ} (hs : s ≠ 1) :
    analyticOrderNatAt zetaE s = analyticOrderNatAt riemannZeta s := by
  simp [analyticOrderNatAt, zetaE_order hs]

/-! ### The residue theorem for `-ζ'/ζ · φ_t` -/

/-- The integrand `-ζ'/ζ(s) · W_h(s - 1/2) e^{(s - 1/2) t}`. -/
def Gt (h t : ℝ) (s : ℂ) : ℂ := -(deriv riemannZeta s / riemannZeta s) * phi h t s

/-- The logarithmic derivative of ζ at a point off the zeros and the pole, from a factorization
`(s - 1) ζ(s) = ∏ (s - ρ)^{n_ρ} g(s)`. -/
theorem logDeriv_zeta_split {g : ℂ → ℂ} (Z : Finset ℂ) {s : ℂ} (hs1 : s ≠ 1)
    (hs0 : riemannZeta s ≠ 0) (hsZ : ∀ ρ ∈ Z, s ≠ ρ) (hg : g s ≠ 0)
    (hgd : DifferentiableAt ℂ g s)
    (hfg : ∀ u, zetaE u = (∏ ρ ∈ Z, (u - ρ) ^ analyticOrderNatAt zetaE ρ) * g u) :
    deriv riemannZeta s / riemannZeta s =
      (∑ ρ ∈ Z, (analyticOrderNatAt zetaE ρ : ℂ) / (s - ρ)) + deriv g s / g s - (s - 1)⁻¹ := by
  have hE : logDeriv zetaE s = (∑ ρ ∈ Z, (analyticOrderNatAt zetaE ρ : ℂ) / (s - ρ)) +
      logDeriv g s := by
    have h := logDeriv_factored Z (fun ρ => analyticOrderNatAt zetaE ρ) hsZ hg hgd
    rw [← show zetaE = fun u => (∏ ρ ∈ Z, (u - ρ) ^ analyticOrderNatAt zetaE ρ) * g u from
      funext hfg] at h
    exact h
  have hE' : logDeriv zetaE s = logDeriv (fun u : ℂ => u - 1) s + logDeriv riemannZeta s := by
    have hev := zetaE_eventuallyEq hs1
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    rw [← logDeriv_apply]
    exact logDeriv_mul s (sub_ne_zero.mpr hs1) hs0 (by fun_prop) (differentiableAt_riemannZeta hs1)
  have hl : logDeriv (fun u : ℂ => u - 1) s = (s - 1)⁻¹ := by
    rw [logDeriv_apply]
    have : deriv (fun u : ℂ => u - 1) s = 1 := ((hasDerivAt_id' s).sub_const 1).deriv
    rw [this, one_div]
  rw [← logDeriv_apply, ← logDeriv_apply]
  rw [hE', hl] at hE
  linear_combination hE

/-- **A3.3, residue theorem on a rectangle.** Let `T₁, T₂ > 1` be heights at which ζ has no
zeros for `-1/2 ≤ re s ≤ 2`. On the rectangle with corners `-1/2 - iT₁` and `2 + iT₂`, the
boundary integral of `-ζ'/ζ · φ_t` is `2πi (φ_t(1) - ∑_ρ n_ρ φ_t(ρ))`, summed over the zeros
`ρ ≠ 1` inside, with multiplicity. -/
theorem zeta_rect {h : ℝ} (hh : 0 < h) (t : ℝ) {T₁ T₂ : ℝ} (h1 : 1 < T₁) (h2 : 1 < T₂)
    (hbot : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 2 → riemannZeta (σ + (-T₁ : ℝ) * I) ≠ 0)
    (htop : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 2 → riemannZeta (σ + T₂ * I) ≠ 0) :
    ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ (riemannZeta ρ = 0 ∧ ρ ≠ 1 ∧ -1 / 2 ≤ ρ.re ∧ ρ.re ≤ 2 ∧
        -T₁ ≤ ρ.im ∧ ρ.im ≤ T₂)) ∧
      rectInt (Gt h t) ((-1 / 2 : ℝ) + (-T₁ : ℝ) * I) ((2 : ℝ) + T₂ * I) =
        2 * π * I * (phi h t 1 -
          ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * phi h t ρ) := by
  classical
  set z0 : ℂ := (-1 / 2 : ℝ) + (-T₁ : ℝ) * I with hz0
  set w0 : ℂ := (2 : ℝ) + T₂ * I with hw0
  have hz0re : z0.re = -1 / 2 := by simp [hz0]
  have hz0im : z0.im = -T₁ := by simp [hz0]
  have hw0re : w0.re = 2 := by simp [hw0]
  have hw0im : w0.im = T₂ := by simp [hw0]
  set R := [[z0.re, w0.re]] ×ℂ [[z0.im, w0.im]] with hR
  have hmemR : ∀ s : ℂ, s ∈ R ↔ (-1 / 2 ≤ s.re ∧ s.re ≤ 2 ∧ -T₁ ≤ s.im ∧ s.im ≤ T₂) := by
    intro s
    rw [hR, mem_reProdIm, hz0re, hz0im, hw0re, hw0im, uIcc_of_le (by norm_num),
      uIcc_of_le (by linarith), mem_Icc, mem_Icc]
    tauto
  have hRc : IsCompact R := isCompact_uIcc.reProdIm isCompact_uIcc
  have han : AnalyticOnNhd ℂ zetaE R := fun s _ => zetaE_analyticAt s
  set D := MeromorphicOn.divisor zetaE R
  have hfs : D.support.Finite := D.finiteSupport hRc
  set Z := hfs.toFinset with hZdef
  have hZmem : ∀ ρ, ρ ∈ Z ↔ ρ ∈ R ∧ zetaE ρ = 0 := by
    intro ρ
    rw [hZdef, Finite.mem_toFinset, Function.mem_support]
    constructor
    · intro hρ
      have hρR : ρ ∈ R := by
        by_contra hn
        exact hρ (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem D hn)
      refine ⟨hρR, ?_⟩
      by_contra h0
      apply hρ
      rw [divisor_eq_order han hρR (zetaE_order_ne_top ρ)]
      have : analyticOrderAt zetaE ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr h0)
      simp [analyticOrderNatAt, this]
    · rintro ⟨hρR, h0⟩ h
      rw [divisor_eq_order han hρR (zetaE_order_ne_top ρ)] at h
      have hne : analyticOrderAt zetaE ρ ≠ 0 := by
        rw [Ne, analyticOrderAt_eq_zero]; push_neg; exact ⟨han ρ hρR, h0⟩
      apply hne
      have h' : analyticOrderNatAt zetaE ρ = 0 := by exact_mod_cast h
      rw [← Nat.cast_analyticOrderNatAt (zetaE_order_ne_top ρ), h']
      rfl
  have hZne1 : ∀ ρ ∈ Z, ρ ≠ 1 := fun ρ hρ h => by
    have := ((hZmem ρ).mp hρ).2
    rw [h, zetaE_one] at this
    exact one_ne_zero this
  have hZchar : ∀ ρ, ρ ∈ Z ↔ (riemannZeta ρ = 0 ∧ ρ ≠ 1 ∧ -1 / 2 ≤ ρ.re ∧ ρ.re ≤ 2 ∧
      -T₁ ≤ ρ.im ∧ ρ.im ≤ T₂) := by
    intro ρ
    rw [hZmem, hmemR, zetaE_eq_zero_iff]
    tauto
  refine ⟨Z, hZchar, ?_⟩
  obtain ⟨g, hg, hfg, hgZ⟩ := factor_zeros han Z (fun ρ hρ => ((hZmem ρ).mp hρ).1)
    (fun ρ _ => zetaE_order_ne_top ρ)
  have hg0 : ∀ s ∈ R, g s ≠ 0 := by
    intro s hs h0
    by_cases hsZ : s ∈ Z
    · exact hgZ s hsZ h0
    · exact hsZ ((hZmem s).mpr ⟨hs, by rw [hfg s, h0, mul_zero]⟩)
  -- the boundary avoids the pole and the zeros
  have hbd : ∀ s ∈ bd z0 w0, s ≠ 1 ∧ riemannZeta s ≠ 0 := by
    rintro s ⟨hsR, hs⟩
    obtain ⟨r1, r2, i1, i2⟩ := (hmemR s).mp hsR
    rw [hz0re, hz0im, hw0re, hw0im] at hs
    have hsre := Complex.re_add_im s
    refine ⟨fun h => ?_, ?_⟩
    · subst h; simp at hs; rcases hs with h | h | h <;> linarith
    rcases hs with h | h | h | h
    · rw [← hsre, h]
      simpa using zeta_ne_zero_left s.im
    · exact riemannZeta_ne_zero_of_one_lt_re (by linarith)
    · rw [← hsre, h]; exact hbot s.re r1 r2
    · rw [← hsre, h]; exact htop s.re r1 r2
  have hbdZ : ∀ s ∈ bd z0 w0, ∀ ρ ∈ Z, s ≠ ρ := by
    intro s hs ρ hρ he
    subst he
    obtain ⟨h0, -⟩ := (hZchar s).mp hρ
    exact (hbd s hs).2 h0
  -- zeros lie strictly inside
  have hinside : ∀ ρ ∈ Z, z0.re < ρ.re ∧ ρ.re < w0.re ∧ z0.im < ρ.im ∧ ρ.im < w0.im := by
    intro ρ hρ
    obtain ⟨h0, -, r1, r2, i1, i2⟩ := (hZchar ρ).mp hρ
    have hρR : ρ ∈ R := ((hZmem ρ).mp hρ).1
    have hnot : ∀ hc : (ρ.re = z0.re ∨ ρ.re = w0.re ∨ ρ.im = z0.im ∨ ρ.im = w0.im), False :=
      fun hc => (hbd ρ ⟨hρR, hc⟩).2 h0
    rw [hz0re, hz0im, hw0re, hw0im] at hnot ⊢
    refine ⟨lt_of_le_of_ne r1 fun e => hnot (Or.inl e.symm), lt_of_le_of_ne r2 fun e =>
      hnot (Or.inr (Or.inl e)), lt_of_le_of_ne i1 fun e => hnot (Or.inr (Or.inr (Or.inl e.symm))),
      lt_of_le_of_ne i2 fun e => hnot (Or.inr (Or.inr (Or.inr e)))⟩
  have h1in : z0.re < (1 : ℂ).re ∧ (1 : ℂ).re < w0.re ∧ z0.im < (1 : ℂ).im ∧ (1 : ℂ).im < w0.im := by
    rw [hz0re, hz0im, hw0re, hw0im]
    simp only [one_re, one_im]
    exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  have h1Z : (1 : ℂ) ∉ Z := fun h => hZne1 1 h rfl
  -- the analytic part
  set φ := phi h t with hφ
  set n : ℂ → ℂ := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℂ) with hn
  set H : ℂ → ℂ := fun s => dslope φ 1 s - ∑ ρ ∈ Z, n ρ * dslope φ ρ s -
    φ s * (deriv g s / g s) with hH
  have hHd : DifferentiableOn ℂ H R := by
    intro s hs
    have hgs := hg s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    refine ((dslope_phi_differentiable hh.ne' t 1 s).sub
      (DifferentiableAt.fun_sum fun ρ _ =>
        (dslope_phi_differentiable hh.ne' t ρ s).const_mul _)).sub
      ((phi_differentiable hh.ne' t s).mul ?_)
    exact (hgs.deriv.differentiableAt).div hgs.differentiableAt (hg0 s hs)
  set c : ℂ → ℂ := fun a => if a = 1 then φ 1 else -(n a * φ a) with hc
  have hA : ∀ a ∈ insert 1 Z, z0.re < a.re ∧ a.re < w0.re ∧ z0.im < a.im ∧ a.im < w0.im := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact h1in
    · exact hinside a ha
  have hGeq : ∀ s ∈ bd z0 w0, Gt h t s = H s + ∑ a ∈ insert 1 Z, c a * (s - a)⁻¹ := by
    intro s hs
    obtain ⟨hs1, hs0⟩ := hbd s hs
    have hsZ := hbdZ s hs
    have hsR : s ∈ R := hs.1
    have hsplit := logDeriv_zeta_split Z hs1 hs0 hsZ (hg0 s hsR) (hg s hsR).differentiableAt hfg
    have hsum1 : ∑ ρ ∈ Z, (analyticOrderNatAt zetaE ρ : ℂ) / (s - ρ) =
        ∑ ρ ∈ Z, n ρ * (s - ρ)⁻¹ :=
      Finset.sum_congr rfl fun ρ hρ => by
        rw [zetaE_orderNat (hZne1 ρ hρ), div_eq_mul_inv]
    have hsum2 : ∑ ρ ∈ Z, n ρ * dslope φ ρ s =
        ∑ ρ ∈ Z, n ρ * (φ s * (s - ρ)⁻¹) + ∑ ρ ∈ Z, -(n ρ * φ ρ) * (s - ρ)⁻¹ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [dslope_of_ne _ (hsZ ρ hρ), slope_def_field]
      have : s - ρ ≠ 0 := sub_ne_zero.mpr (hsZ ρ hρ)
      field_simp
      ring
    have hsum3 : ∑ a ∈ insert 1 Z, c a * (s - a)⁻¹ =
        φ 1 * (s - 1)⁻¹ + ∑ ρ ∈ Z, -(n ρ * φ ρ) * (s - ρ)⁻¹ := by
      rw [Finset.sum_insert h1Z]
      congr 1
      · simp [hc]
      · refine Finset.sum_congr rfl fun ρ hρ => ?_
        simp [hc, hZne1 ρ hρ]
    have hsum4 : ∑ ρ ∈ Z, n ρ * (φ s * (s - ρ)⁻¹) = φ s * ∑ ρ ∈ Z, n ρ * (s - ρ)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    have hd1 : dslope φ 1 s = (φ s - φ 1) * (s - 1)⁻¹ := by
      rw [dslope_of_ne _ hs1, slope_def_field, div_eq_mul_inv]
    simp only [Gt, hH]
    rw [hsplit, hsum1, hsum3, hsum2, hsum4, hd1]
    ring
  rw [rect_residue (insert 1 Z) c hA hHd hGeq, Finset.sum_insert h1Z]
  have : ∑ ρ ∈ Z, c ρ = -∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * phi h t ρ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ρ hρ => by simp [hc, hn, hZne1 ρ hρ, hφ]
  rw [this]
  simp [hc, hφ]
  ring

end Theorem11.Residue

#print axioms Theorem11.Residue.rectInt_inv
#print axioms Theorem11.Residue.rect_residue
#print axioms Theorem11.Residue.zetaE_analyticAt
#print axioms Theorem11.Residue.zetaE_order
#print axioms Theorem11.Residue.phi_differentiable
#print axioms Theorem11.Residue.zeta_rect
