import ZetaZeros
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.LogDeriv

/-! A3.2: bounds for `ζ'/ζ`.

A Landau-type lemma: on a disc where an analytic `f` is bounded above and bounded below at the
centre, `f'/f` minus the partial fractions of its zeros is `O(log (M/m) + N)`. It is built from
the Schwarz lemma (Borel–Carathéodory), primitives on discs and the maximum modulus principle.
Applied to ζ on discs centred at `2 + iT`, it bounds `ζ'/ζ` on the line `re s = -1/2` and on
horizontal segments at heights away from the zeros. -/
noncomputable section
open Set Filter Complex Metric
open scoped Topology Real
namespace Theorem11.LogDeriv

/-! ### Borel–Carathéodory -/

/-- **Borel–Carathéodory, derivative form.** If `u` is holomorphic on `ball c R`, `u c = 0` and
`re u < A` there, then `‖u' z‖ ≤ 2 A r / ((R - r) (r - r'))` for `‖z - c‖ ≤ r'`. -/
theorem borel_caratheodory {u : ℂ → ℂ} {c : ℂ} {R r r' A : ℝ} (hr' : 0 < r') (hr'r : r' < r)
    (hrR : r < R) (hA : 0 < A) (hu : DifferentiableOn ℂ u (ball c R)) (hu0 : u c = 0)
    (hre : ∀ z ∈ ball c R, (u z).re < A) {z : ℂ} (hz : ‖z - c‖ ≤ r') :
    ‖deriv u z‖ ≤ 2 * A * r / ((R - r) * (r - r')) := by
  have hR : 0 < R := hr'.trans (hr'r.trans hrR)
  have hden : ∀ w ∈ ball c R, (2 * A : ℂ) - u w ≠ 0 := by
    intro w hw h0
    have := congrArg Complex.re h0
    simp at this
    linarith [hre w hw]
  set φ : ℂ → ℂ := fun w => u w / ((2 * A : ℂ) - u w) with hφ
  have hφd : DifferentiableOn ℂ φ (ball c R) :=
    hu.div ((differentiableOn_const _).sub hu) hden
  have hlt : ∀ w ∈ ball c R, ‖u w‖ < ‖(2 * A : ℂ) - u w‖ := by
    intro w hw
    have h1 : ‖u w‖ ^ 2 < ‖(2 * A : ℂ) - u w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat]
      nlinarith [hre w hw]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1
  have hφ1 : ∀ w ∈ ball c R, ‖φ w‖ < 1 := by
    intro w hw
    rw [hφ, norm_div, div_lt_one (norm_pos_iff.mpr (hden w hw))]
    exact hlt w hw
  have hφc : φ c = 0 := by simp [hφ, hu0]
  have hmaps : MapsTo φ (ball c R) (ball (φ c) 1) := by
    intro w hw
    rw [hφc, mem_ball, dist_zero_right]
    exact hφ1 w hw
  -- Schwarz: `‖φ w‖ ≤ ‖w - c‖ / R`
  have hsch : ∀ w ∈ ball c R, ‖φ w‖ ≤ ‖w - c‖ / R := by
    intro w hw
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hφd hmaps hw
    rw [hφc, dist_zero_right, dist_eq_norm] at this
    calc ‖φ w‖ ≤ 1 / R * ‖w - c‖ := this
      _ = ‖w - c‖ / R := by ring
  -- `u = 2Aφ/(1+φ)`, so `‖u‖ ≤ 2A r/(R - r)` on `closedBall c r`
  have hbound : ∀ w ∈ closedBall c r, ‖u w‖ ≤ 2 * A * r / (R - r) := by
    intro w hw
    have hwR : w ∈ ball c R := mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hw) hrR)
    have hwr : ‖w - c‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.mp hw
    have hp : ‖φ w‖ ≤ r / R :=
      (hsch w hwR).trans (div_le_div_of_nonneg_right hwr hR.le)
    have hid : u w * (1 + φ w) = 2 * A * φ w := by
      simp only [hφ]
      field_simp [hden w hwR]
      ring
    have h1 : 1 - ‖φ w‖ ≤ ‖1 + φ w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-φ w)
      simp only [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith
    have hrR' : r / R < 1 := (div_lt_one hR).mpr hrR
    have hpos : 0 < 1 - ‖φ w‖ := by linarith
    have hnorm : ‖u w‖ * (1 - ‖φ w‖) ≤ 2 * A * ‖φ w‖ := by
      calc ‖u w‖ * (1 - ‖φ w‖) ≤ ‖u w‖ * ‖1 + φ w‖ :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖u w * (1 + φ w)‖ := (norm_mul _ _).symm
        _ = 2 * A * ‖φ w‖ := by
            rw [hid, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hA]
    have hfrac : ‖φ w‖ / (1 - ‖φ w‖) ≤ (r / R) / (1 - r / R) := by
      exact div_le_div₀ (div_nonneg (hr'.trans hr'r).le hR.le) hp (by linarith) (by linarith)
    have hrr : (r / R) / (1 - r / R) = r / (R - r) := by
      field_simp
    calc ‖u w‖ ≤ 2 * A * (‖φ w‖ / (1 - ‖φ w‖)) := by
          rw [mul_div_assoc', le_div_iff₀ hpos]; exact hnorm
      _ ≤ 2 * A * (r / (R - r)) := by
          rw [← hrr]; exact mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 2 * A * r / (R - r) := by ring
  -- Cauchy estimate on `ball z (r - r')`
  have hρ : 0 < r - r' := by linarith
  have hsub : closedBall z (r - r') ⊆ closedBall c r := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
      _ ≤ (r - r') + r' := add_le_add hw hz
      _ = r := by ring
  have hsubR : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
  have hdc : DiffContOnCl ℂ u (ball z (r - r')) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z hρ.ne']
    exact hu.mono (hsub.trans hsubR)
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdc
    (fun w hw => hbound w (hsub (sphere_subset_closedBall hw)))
  calc ‖deriv u z‖ ≤ 2 * A * r / (R - r) / (r - r') := this
    _ = 2 * A * r / ((R - r) * (r - r')) := by rw [div_div]

/-! ### Dividing out zeros -/

/-- Divide `f` by its zeros at the points of `Z`, each to its full multiplicity. -/
theorem factor_zeros {f : ℂ → ℂ} {S : Set ℂ} (hf : AnalyticOnNhd ℂ f S) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ S) (hfin : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g S ∧
      (∀ s, f s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt f ρ) * g s) ∧ ∀ ρ ∈ Z, g ρ ≠ 0 := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨f, hf, fun s => by simp, fun ρ hρ => by simp at hρ⟩
  | insert a Z ha IH =>
    obtain ⟨g, hg, hfg, hgZ⟩ := IH (fun ρ hρ => hZ ρ (Finset.mem_insert_of_mem hρ))
      (fun ρ hρ => hfin ρ (Finset.mem_insert_of_mem hρ))
    have haS : a ∈ S := hZ a (Finset.mem_insert_self a Z)
    set P : ℂ → ℂ := fun s => ∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt f ρ with hP
    have hPa : P a ≠ 0 := by
      simp only [hP]
      refine Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr ?_)
      rintro rfl; exact ha hρ
    have hPan : AnalyticAt ℂ P a := by
      simp only [hP]
      exact Finset.analyticAt_fun_prod _ fun ρ _ => (analyticAt_id.sub analyticAt_const).pow _
    have hfeq : f = P * g := funext fun s => hfg s
    -- the order of `g` at `a` is that of `f`
    have hord : analyticOrderAt f a = analyticOrderAt g a := by
      rw [hfeq, analyticOrderAt_mul hPan (hg a haS),
        analyticOrderAt_eq_zero.mpr (Or.inr hPa), zero_add]
    set n := analyticOrderNatAt f a with hn
    have hgn : analyticOrderAt g a = n := by
      rw [← hord, hn, Nat.cast_analyticOrderNatAt (hfin a (Finset.mem_insert_self a Z))]
    obtain ⟨q, hq, hqa, hgq⟩ := ((hg a haS).analyticOrderAt_eq_natCast).mp hgn
    set g' : ℂ → ℂ := fun s => if s = a then q a else g s / (s - a) ^ n with hg'
    have hg'q : g' =ᶠ[𝓝 a] q := by
      filter_upwards [hgq] with z hz
      by_cases hza : z = a
      · subst hza; simp [hg']
      · simp only [hg', if_neg hza, hz, smul_eq_mul]
        field_simp [pow_ne_zero n (sub_ne_zero.mpr hza)]
    refine ⟨g', fun s hs => ?_, fun s => ?_, fun ρ hρ => ?_⟩
    · by_cases hsa : s = a
      · subst hsa; exact hq.congr hg'q.symm
      · have hev : (fun z => g z / (z - a) ^ n) =ᶠ[𝓝 s] g' := by
          filter_upwards [isOpen_ne.mem_nhds hsa] with z hz
          simp [hg', if_neg hz]
        exact ((hg s hs).div ((analyticAt_id.sub analyticAt_const).pow n)
          (pow_ne_zero n (sub_ne_zero.mpr hsa))).congr hev
    · rw [Finset.prod_insert ha]
      by_cases hsa : s = a
      · subst hsa
        have := hgq.self_of_nhds
        simp only [smul_eq_mul] at this
        simp only [hg', if_pos rfl]
        rw [hfg, this]
        ring
      · simp only [hg', if_neg hsa]
        rw [hfg]
        field_simp [pow_ne_zero n (sub_ne_zero.mpr hsa)]
        ring
    · rcases Finset.mem_insert.mp hρ with rfl | hρZ
      · simpa [hg'] using hqa
      · have hρa : ρ ≠ a := fun h => ha (h ▸ hρZ)
        simp only [hg', if_neg hρa]
        exact div_ne_zero (hgZ ρ hρZ) (pow_ne_zero n (sub_ne_zero.mpr hρa))

/-! ### The Landau lemma -/

/-- The logarithmic derivative of `∏ (s - ρ)^{n_ρ} · g`. -/
theorem logDeriv_factored {g : ℂ → ℂ} (Z : Finset ℂ) (n : ℂ → ℕ) {s : ℂ}
    (hs : ∀ ρ ∈ Z, s ≠ ρ) (hg : g s ≠ 0) (hgd : DifferentiableAt ℂ g s) :
    logDeriv (fun z => (∏ ρ ∈ Z, (z - ρ) ^ n ρ) * g z) s =
      (∑ ρ ∈ Z, (n ρ : ℂ) / (s - ρ)) + logDeriv g s := by
  have hP : (∏ ρ ∈ Z, (s - ρ) ^ n ρ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hs ρ hρ))
  have hPd : DifferentiableAt ℂ (fun z => ∏ ρ ∈ Z, (z - ρ) ^ n ρ) s := by
    fun_prop
  rw [logDeriv_mul s hP hg hPd hgd]
  congr 1
  rw [logDeriv_prod Z (fun ρ z => (z - ρ) ^ n ρ) s
    (fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hs ρ hρ))) (fun ρ _ => by fun_prop)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [logDeriv_fun_pow (by fun_prop) (n ρ), logDeriv_apply]
  have : deriv (fun z : ℂ => z - ρ) s = 1 := by
    exact ((hasDerivAt_id' s).sub_const ρ).deriv
  rw [this]
  field_simp [sub_ne_zero.mpr (hs ρ hρ)]

/-- **Landau's lemma.** Let `f` be analytic on `closedBall c R`, `‖f‖ ≤ M` there and
`‖f c‖ ≥ m > 0`. Let `Z` list the zeros of `f` in `closedBall c r₁`, of total multiplicity `N`.
For `‖s - c‖ ≤ r'` with `f s ≠ 0`,
`‖f'(s)/f(s) - ∑_ρ n_ρ/(s - ρ)‖ ≤ 2r/((r₁ - r)(r - r')) · (log (M/m) + N log (r₁/(R - r₁)) + 1)`. -/
theorem landau {f : ℂ → ℂ} {c : ℂ} {R r₁ r r' M m : ℝ} (hr' : 0 < r') (h1 : r' < r)
    (h2 : r < r₁) (h3 : r₁ < R) (h4 : R ≤ 2 * r₁)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M)
    (hm : 0 < m) (hfc : m ≤ ‖f c‖) (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ ∈ closedBall c r₁)
    (hZ0 : ∀ ρ ∈ Z, f ρ = 0) (hZall : ∀ z ∈ closedBall c r₁, f z = 0 → z ∈ Z)
    (hfin : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) {s : ℂ} (hs : ‖s - c‖ ≤ r') (hfs : f s ≠ 0) :
    ‖deriv f s / f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤
      2 * r / ((r₁ - r) * (r - r')) *
        (Real.log (M / m) + (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) * Real.log (r₁ / (R - r₁)) + 1) := by
  set N : ℝ := ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) with hN
  set n : ℂ → ℕ := fun ρ => analyticOrderNatAt f ρ with hn
  have hR : 0 < R := by linarith
  have hr₁ : 0 < r₁ := by linarith
  have hRr : 0 < R - r₁ := by linarith
  obtain ⟨g, hg, hfg, hgZ⟩ := factor_zeros hf Z
    (fun ρ hρ => closedBall_subset_closedBall h3.le (hZ ρ hρ)) hfin
  set P : ℂ → ℂ := fun z => ∏ ρ ∈ Z, (z - ρ) ^ n ρ with hP
  have hfeq : f = fun z => P z * g z := funext hfg
  -- `g` has no zeros on `closedBall c r₁`
  have hg0 : ∀ z ∈ closedBall c r₁, g z ≠ 0 := by
    intro z hz h0
    by_cases hzZ : z ∈ Z
    · exact hgZ z hzZ h0
    · exact hzZ (hZall z hz (by rw [hfg z, h0, mul_zero]))
  have hsr₁ : s ∈ closedBall c r₁ := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hsZ : ∀ ρ ∈ Z, s ≠ ρ := by
    rintro ρ hρ rfl
    exact hfs (hZ0 s hρ)
  have hgs : g s ≠ 0 := hg0 s hsr₁
  have hgdiff : ∀ z ∈ closedBall c R, DifferentiableAt ℂ g z := fun z hz =>
    (hg z hz).differentiableAt
  have hball : ball c r₁ ⊆ closedBall c R :=
    ball_subset_ball h3.le |>.trans ball_subset_closedBall
  -- the logarithmic derivative splits
  have hsplit : deriv f s / f s =
      (∑ ρ ∈ Z, (n ρ : ℂ) / (s - ρ)) + deriv g s / g s := by
    rw [← logDeriv_apply, ← logDeriv_apply, hfeq]
    exact logDeriv_factored Z n hsZ hgs (hgdiff s (closedBall_subset_closedBall h3.le hsr₁))
  -- a primitive of `g'/g` on `ball c r₁`
  set G : ℂ → ℂ := fun z => deriv g z / g z with hG
  have hGd : DifferentiableOn ℂ G (ball c r₁) := by
    intro z hz
    have hzR : z ∈ closedBall c R := hball hz
    exact (((hg z hzR).deriv).differentiableAt.div (hgdiff z hzR)
      (hg0 z (ball_subset_closedBall hz))).differentiableWithinAt
  obtain ⟨H, hH⟩ := hGd.isExactOn_ball
  have hcball : c ∈ ball c r₁ := mem_ball_self hr₁
  -- `g = g c · exp (H - H c)` on the ball
  have hk : ∀ z ∈ ball c r₁, g z * exp (-H z) = g c * exp (-H c) := by
    intro z hz
    have hdk : ∀ w ∈ ball c r₁, HasDerivAt (fun w => g w * exp (-H w)) 0 w := by
      intro w hw
      have h1 := (hgdiff w (hball hw)).hasDerivAt
      have h2 := ((hH w hw).neg).cexp
      convert h1.mul h2 using 1
      simp only [hG]
      field_simp [hg0 w (ball_subset_closedBall hw)]
      ring
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r₁).isPreconnected
      (fun w hw => (hdk w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hdk w hw).deriv) hz hcball
  set u : ℂ → ℂ := fun z => H z - H c with hu
  have hgu : ∀ z ∈ ball c r₁, ‖g z‖ = ‖g c‖ * Real.exp (u z).re := by
    intro z hz
    have h := hk z hz
    have he : g z = g c * exp (H z - H c) := by
      have e1 : g z = exp (H z) * (g z * exp (-H z)) := by
        rw [mul_left_comm, ← Complex.exp_add]; simp
      rw [e1, h, sub_eq_add_neg, Complex.exp_add]; ring
    rw [he, norm_mul, Complex.norm_exp]
  -- upper bound on `‖g‖` from the maximum modulus principle
  set K : ℕ := ∑ ρ ∈ Z, n ρ with hK
  have hNK : N = K := by rw [hN, hK]; push_cast; rfl
  have hPlow : ∀ w ∈ sphere c R, (R - r₁) ^ K ≤ ‖P w‖ := by
    intro w hw
    have hge : ∀ ρ ∈ Z, R - r₁ ≤ ‖w - ρ‖ := by
      intro ρ hρ
      have h1 := mem_sphere_iff_norm.mp hw
      have h2 : ‖ρ - c‖ ≤ r₁ := by rw [← dist_eq_norm]; exact mem_closedBall.mp (hZ ρ hρ)
      have := norm_sub_norm_le (w - c) (ρ - c)
      rw [show w - c - (ρ - c) = w - ρ by ring] at this
      linarith
    simp only [hP, norm_prod, norm_pow]
    rw [hK, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun _ _ => by positivity)
      (fun ρ hρ => pow_le_pow_left₀ hRr.le (hge ρ hρ) _)
  have hPup : ‖P c‖ ≤ r₁ ^ K := by
    simp only [hP, norm_prod, norm_pow]
    rw [hK, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun _ _ => by positivity) (fun ρ hρ => pow_le_pow_left₀
      (norm_nonneg _) ?_ _)
    rw [norm_sub_rev, ← dist_eq_norm]; exact mem_closedBall.mp (hZ ρ hρ)
  have hMpos : 0 < M := hm.trans_le (hfc.trans (hM c (mem_closedBall_self hR.le)))
  have hgup : ∀ z ∈ closedBall c R, ‖g z‖ ≤ M / (R - r₁) ^ K := by
    intro z hz
    have hdc : DiffContOnCl ℂ g (ball c R) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball c hR.ne']
      exact fun w hw => (hgdiff w hw).differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc ?_
      (by rwa [closure_ball c hR.ne'])
    intro w hw
    rw [frontier_ball c hR.ne'] at hw
    rw [le_div_iff₀ (by positivity)]
    calc ‖g w‖ * (R - r₁) ^ K ≤ ‖g w‖ * ‖P w‖ :=
          mul_le_mul_of_nonneg_left (hPlow w hw) (norm_nonneg _)
      _ = ‖f w‖ := by rw [hfg w, norm_mul, mul_comm]
      _ ≤ M := hM w (sphere_subset_closedBall hw)
  have hgc : m / r₁ ^ K ≤ ‖g c‖ := by
    rw [div_le_iff₀ (by positivity)]
    calc m ≤ ‖f c‖ := hfc
      _ = ‖P c‖ * ‖g c‖ := by rw [hfg c, norm_mul]
      _ ≤ r₁ ^ K * ‖g c‖ := mul_le_mul_of_nonneg_right hPup (norm_nonneg _)
      _ = ‖g c‖ * r₁ ^ K := by ring
  -- the real part of `u` is bounded above
  have hgc0 : 0 < ‖g c‖ := norm_pos_iff.mpr (hg0 c (mem_closedBall_self hr₁.le))
  have hlogM : Real.log (M / m) = Real.log M - Real.log m := Real.log_div hMpos.ne' hm.ne'
  have hlogr : Real.log (r₁ / (R - r₁)) = Real.log r₁ - Real.log (R - r₁) :=
    Real.log_div hr₁.ne' hRr.ne'
  have hlc : Real.log m - K * Real.log r₁ ≤ Real.log ‖g c‖ := by
    have := Real.log_le_log (by positivity) hgc
    rwa [Real.log_div hm.ne' (by positivity), Real.log_pow] at this
  set A : ℝ := Real.log (M / m) + N * Real.log (r₁ / (R - r₁)) + 1 with hA
  have hre : ∀ z ∈ ball c r₁, (u z).re < A := by
    intro z hz
    have hz0 : 0 < ‖g z‖ := norm_pos_iff.mpr (hg0 z (ball_subset_closedBall hz))
    have hlz : Real.log ‖g z‖ ≤ Real.log M - K * Real.log (R - r₁) := by
      have := Real.log_le_log hz0 (hgup z (hball hz))
      rwa [Real.log_div hMpos.ne' (by positivity), Real.log_pow] at this
    have hrel : Real.log ‖g z‖ = Real.log ‖g c‖ + (u z).re := by
      rw [hgu z hz, Real.log_mul hgc0.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [hA, hlogM, hlogr, hNK]
    nlinarith
  have hApos : 0 < A := by
    have h1 : 0 ≤ Real.log (M / m) :=
      Real.log_nonneg ((one_le_div hm).mpr (hfc.trans (hM c (mem_closedBall_self hR.le))))
    have h2 : 0 ≤ Real.log (r₁ / (R - r₁)) :=
      Real.log_nonneg ((one_le_div hRr).mpr (by linarith))
    have h3 : 0 ≤ N := by rw [hNK]; positivity
    have := mul_nonneg h3 h2
    linarith
  have hsball : s ∈ ball c r₁ := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hud : DifferentiableOn ℂ u (ball c r₁) := fun w hw =>
    ((hH w hw).differentiableAt.sub_const (H c)).differentiableWithinAt
  have hbc := borel_caratheodory hr' h1 h2 hApos hud (by simp [hu]) hre hs
  have hdu : deriv u s = G s := ((hH s hsball).sub_const (H c)).deriv
  rw [hsplit, add_sub_cancel_left]
  calc ‖deriv g s / g s‖ = ‖deriv u s‖ := by rw [hdu]
    _ ≤ 2 * A * r / ((r₁ - r) * (r - r')) := hbc
    _ = 2 * r / ((r₁ - r) * (r - r')) * A := by ring

/-! ### Application to ζ on discs centred at `2 + iT` -/

open Theorem11.Energy Theorem11.Growth Theorem11.Zeros
open Real (circleAverage circleAverage_mono_on_of_le_circle)

/-- On the disc of radius `11/4` around `2 + iT`, `|T| ≥ 4`, ζ is bounded by `K·16(1+|T|)²`. -/
theorem zeta_disc_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ T : ℝ, 4 ≤ |T| → ∀ x : ℂ,
    ‖x - (2 + T * I)‖ ≤ 11 / 4 → ‖riemannZeta x‖ ≤ K * 16 * (1 + |T|) ^ 2 := by
  obtain ⟨C, hC, hgrowth⟩ := zeta_growth_strip
  refine ⟨max C 1, le_max_right _ _, fun T hT x hx => ?_⟩
  set c : ℂ := 2 + T * I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hcim : c.im = T := by simp [hc]
  obtain ⟨hre, him⟩ := re_im_close (x := x) (c := c)
  rw [hcre] at hre
  rw [hcim] at him
  have hre' := abs_le.mp (hre.trans hx)
  have him' := abs_le.mp (him.trans hx)
  have h1 : 1 ≤ |x.im| := by
    rcases le_total 0 T with h | h
    · rw [abs_of_nonneg h] at hT
      rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_nonpos h] at hT
      rw [abs_of_neg (by linarith)]; linarith
  have hz := hgrowth x (by linarith) (by linarith) h1
  have hxim : 1 + |x.im| ≤ 4 * (1 + |T|) := by
    have : |x.im| ≤ |T| + 11 / 4 := by
      have := abs_sub_abs_le_abs_sub x.im T
      linarith [le_abs_self (x.im - T), abs_le.mpr ⟨him'.1, him'.2⟩]
    linarith [abs_nonneg T]
  refine hz.trans ?_
  have h0 : 0 ≤ 1 + |x.im| := by linarith [abs_nonneg x.im]
  have hsq : (1 + |x.im|) ^ 2 ≤ 16 * (1 + |T|) ^ 2 := by nlinarith
  calc C * (1 + |x.im|) ^ 2 ≤ max C 1 * (1 + |x.im|) ^ 2 := by
        gcongr; exact le_max_left _ _
    _ ≤ max C 1 * (16 * (1 + |T|) ^ 2) := by gcongr
    _ = max C 1 * 16 * (1 + |T|) ^ 2 := by ring

/-- The zeros of ζ in the disc of radius `27/10` around `2 + iT`, `|T| ≥ 4`, form a finite set,
each with positive real part. -/
theorem zeta_disc_zeros {T : ℝ} (hT : 4 ≤ |T|) : ∃ Z : Finset ℂ,
    (∀ ρ ∈ Z, riemannZeta ρ = 0 ∧ ‖ρ - (2 + T * I)‖ ≤ 27 / 10) ∧
    (∀ z, ‖z - (2 + T * I)‖ ≤ 27 / 10 → riemannZeta z = 0 → z ∈ Z) := by
  set c : ℂ := 2 + T * I with hc
  have hcim : c.im = T := by simp [hc]
  set K' := closedBall c (27 / 10) with hK'
  have hne1 : ∀ x ∈ K', x ≠ 1 := fun x hx => by
    rw [hK', mem_closedBall, dist_eq_norm] at hx
    exact ne_one_of_close hx (by rw [hcim]; linarith)
  have han : AnalyticOnNhd ℂ riemannZeta K' := zeta_analyticOnNhd.mono fun x hx => hne1 x hx
  set D := MeromorphicOn.divisor riemannZeta K'
  have hfs : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  refine ⟨hfs.toFinset, fun ρ hρ => ?_, fun z hz h0 => ?_⟩
  · rw [Finite.mem_toFinset, Function.mem_support] at hρ
    have hρK : ρ ∈ K' := by
      by_contra hn
      exact hρ (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem D hn)
    refine ⟨?_, by rw [← dist_eq_norm]; exact hρK⟩
    by_contra h0
    apply hρ
    rw [divisor_eq_order han hρK (zeta_order_ne_top (hne1 ρ hρK))]
    have : analyticOrderAt riemannZeta ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr h0)
    simp [analyticOrderNatAt, this]
  · have hzK : z ∈ K' := by rw [hK', mem_closedBall, dist_eq_norm]; exact hz
    rw [Finite.mem_toFinset, Function.mem_support,
      divisor_eq_order han hzK (zeta_order_ne_top (hne1 z hzK))]
    have hne : analyticOrderAt riemannZeta z ≠ 0 := by
      rw [Ne, analyticOrderAt_eq_zero]
      push_neg
      exact ⟨han z hzK, h0⟩
    have hfin := zeta_order_ne_top (hne1 z hzK)
    intro h
    apply hne
    have h' : analyticOrderNatAt riemannZeta z = 0 := by exact_mod_cast h
    rw [← Nat.cast_analyticOrderNatAt hfin, h']
    rfl

/-- **Local form of A3.2.** For `|T| ≥ 4`, with `L = log (1 + |T|)`: the zeros of ζ in the disc
of radius `27/10` around `2 + iT` have total multiplicity at most `α + β L`, and on the disc of
radius `51/20`, away from zeros, `ζ'/ζ` differs from their partial fractions by at most
`α + β L`. -/
theorem zeta_local : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ ∀ T : ℝ, 4 ≤ |T| → ∃ Z : Finset ℂ,
    (∀ ρ ∈ Z, riemannZeta ρ = 0 ∧ ‖ρ - (2 + T * I)‖ ≤ 27 / 10) ∧
    (∀ z, ‖z - (2 + T * I)‖ ≤ 27 / 10 → riemannZeta z = 0 → z ∈ Z) ∧
    (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ α + β * Real.log (1 + |T|) ∧
    ∀ s : ℂ, ‖s - (2 + T * I)‖ ≤ 51 / 20 → riemannZeta s ≠ 0 →
      ‖deriv riemannZeta s / riemannZeta s -
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)‖ ≤
        α + β * Real.log (1 + |T|) := by
  obtain ⟨K, hK1, hbound⟩ := zeta_disc_bound
  set m := 2 - π ^ 2 / 6 with hm
  have hm0 : 0 < m := zeta_lower_const_pos
  set lam := Real.log (11 / 4 / (27 / 10)) with hlam
  have hlam0 : 0 < lam := Real.log_pos (by norm_num)
  set l54 := Real.log 54 with hl54
  have hl540 : 0 < l54 := Real.log_pos (by norm_num)
  set a0 := Real.log K + Real.log 16 - Real.log m with ha0
  have hm1 : m < 1 := by
    have := Real.pi_gt_three
    rw [hm]; nlinarith
  have ha00 : 0 < a0 := by
    have h1 := Real.log_nonneg hK1
    have h2 : 0 < Real.log 16 := Real.log_pos (by norm_num)
    have h3 : Real.log m < 0 := Real.log_neg hm0 hm1
    rw [ha0]; linarith
  set K0 : ℝ := 2800 / 3 with hK0
  refine ⟨a0 / lam + K0 * (a0 + 1 + a0 * l54 / lam), 2 / lam + K0 * (2 + 2 * l54 / lam),
    by positivity, by positivity, fun T hT => ?_⟩
  set c : ℂ := 2 + T * I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hcim : c.im = T := by simp [hc]
  set L := Real.log (1 + |T|) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith [abs_nonneg T])
  have han : AnalyticOnNhd ℂ riemannZeta (closedBall c (11 / 4)) :=
    zeta_analyticOnNhd.mono fun x hx => by
      rw [mem_closedBall, dist_eq_norm] at hx
      exact ne_one_of_close hx (by rw [hcim]; linarith)
  have hc0 : riemannZeta c ≠ 0 := norm_pos_iff.mp (zeta_lower_pos (by rw [hcre]))
  set B := K * 16 * (1 + |T|) ^ 2 with hB
  have hB1 : 1 ≤ B := by
    have : 1 ≤ (1 + |T|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg T])
    rw [hB]; nlinarith
  have hlogB : Real.log B = Real.log K + Real.log 16 + 2 * L := by
    have h1 : (0 : ℝ) < 1 + |T| := by linarith [abs_nonneg T]
    rw [hB, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hlogc : Real.log m ≤ Real.log ‖riemannZeta c‖ :=
    Real.log_le_log hm0 (zeta_lower_bound (by rw [hcre]))
  obtain ⟨Z, hZ, hZall⟩ := zeta_disc_zeros hT
  set N : ℝ := ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) with hN
  -- the zero count, from Jensen's formula
  have hJ := jensen_count (by norm_num) (by norm_num) han hc0 Z (fun u hu => (hZ u hu).2)
  have havg : circleAverage (fun z => Real.log ‖riemannZeta z‖) c (11 / 4) ≤ Real.log B := by
    apply circleAverage_mono_on_of_le_circle
    · apply circleIntegrable_log_norm_meromorphicOn
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 11 / 4)]
      exact fun x hx => han.meromorphicOn x (sphere_subset_closedBall hx)
    · intro x hx
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 11 / 4), mem_sphere, dist_eq_norm] at hx
      have hzB := hbound T hT x hx.le
      rcases eq_or_lt_of_le (norm_nonneg (riemannZeta x)) with h0 | h0
      · rw [← h0, Real.log_zero]; exact Real.log_nonneg hB1
      · exact Real.log_le_log h0 hzB
  have hNb : N ≤ (a0 + 2 * L) / lam := by
    rw [le_div_iff₀ hlam0]
    have : N * lam ≤ Real.log B - Real.log ‖riemannZeta c‖ := by
      rw [hN, hlam]; linarith
    rw [ha0]; linarith
  refine ⟨Z, hZ, hZall, ?_, fun s hs hs0 => ?_⟩
  · have : 0 ≤ K0 * (a0 + 1 + a0 * l54 / lam) + K0 * (2 + 2 * l54 / lam) * L := by positivity
    calc N ≤ (a0 + 2 * L) / lam := hNb
      _ = a0 / lam + 2 / lam * L := by ring
      _ ≤ _ := by nlinarith
  -- Landau's lemma
  have hland := landau (c := c) (R := 11 / 4) (r₁ := 27 / 10) (r := 21 / 8) (r' := 51 / 20)
    (M := B) (m := m) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) han
    (fun z hz => hbound T hT z (by rw [← dist_eq_norm]; exact mem_closedBall.mp hz)) hm0
    (zeta_lower_bound (by rw [hcre])) Z
    (fun ρ hρ => by rw [mem_closedBall, dist_eq_norm]; exact (hZ ρ hρ).2)
    (fun ρ hρ => (hZ ρ hρ).1)
    (fun z hz h0 => hZall z (by rw [← dist_eq_norm]; exact mem_closedBall.mp hz) h0)
    (fun ρ hρ => zeta_order_ne_top (ne_one_of_close (hZ ρ hρ).2 (by rw [hcim]; linarith)))
    hs hs0
  have e1 : (2 * (21 / 8) / ((27 / 10 - 21 / 8) * (21 / 8 - 51 / 20)) : ℝ) = K0 := by
    rw [hK0]; norm_num
  have e2 : Real.log (27 / 10 / (11 / 4 - 27 / 10) : ℝ) = l54 := by
    rw [hl54]; norm_num
  have e3 : Real.log (B / m) = a0 + 2 * L := by
    rw [Real.log_div (by positivity) hm0.ne', hlogB, ha0]; ring
  rw [e1, e2, e3, ← hN] at hland
  refine hland.trans ?_
  have hNl : N * l54 ≤ (a0 + 2 * L) / lam * l54 := mul_le_mul_of_nonneg_right hNb hl540.le
  have hid : K0 * (a0 + 2 * L + (a0 + 2 * L) / lam * l54 + 1) + (a0 / lam + 2 / lam * L) =
      a0 / lam + K0 * (a0 + 1 + a0 * l54 / lam) + (2 / lam + K0 * (2 + 2 * l54 / lam)) * L := by
    field_simp
    ring
  have hpos : 0 ≤ a0 / lam + 2 / lam * L := by positivity
  have hK0pos : 0 < K0 := by rw [hK0]; norm_num
  nlinarith

/-- The zeros near `2 + iT`, `|T| ≥ 4`, are nontrivial: positive real part, positive order. -/
theorem disc_zero_facts {T : ℝ} (hT : 4 ≤ |T|) {ρ : ℂ} (hρ : riemannZeta ρ = 0)
    (hd : ‖ρ - (2 + T * I)‖ ≤ 27 / 10) :
    0 < ρ.re ∧ 1 ≤ analyticOrderNatAt riemannZeta ρ := by
  have him : |ρ.im - T| ≤ ‖ρ - (2 + T * I)‖ := by
    simpa using (re_im_close (x := ρ) (c := 2 + T * I)).2
  have hne0 : ρ.im ≠ 0 := by
    intro h0
    rw [h0, zero_sub, abs_neg] at him
    linarith
  have hne1 : ρ ≠ 1 := by rintro rfl; simp at hne0
  refine ⟨zero_re_pos hρ fun ⟨n, hn⟩ => hne0 (by rw [hn]; simp), ?_⟩
  have hfin := zeta_order_ne_top hne1
  have hne : analyticOrderAt riemannZeta ρ ≠ 0 := by
    rw [Ne, analyticOrderAt_eq_zero]
    push_neg
    exact ⟨zeta_analyticOnNhd ρ hne1, hρ⟩
  by_contra h
  push_neg at h
  apply hne
  rw [← Nat.cast_analyticOrderNatAt hfin, Nat.lt_one_iff.mp h]
  rfl

/-- ζ has no zeros on the line `re s = -1/2`. -/
theorem zeta_ne_zero_left (v : ℝ) : riemannZeta (-1 / 2 + v * I) ≠ 0 := by
  intro h0
  have := zero_re_pos h0 fun ⟨n, hn⟩ => by
    have := congrArg Complex.re hn
    simp at this
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  simp at this
  linarith

/-- `ζ'/ζ` is continuous where ζ is nonzero and away from the pole. -/
theorem logDeriv_continuousAt {s : ℂ} (hs : s ≠ 1) (h0 : riemannZeta s ≠ 0) :
    ContinuousAt (fun z => deriv riemannZeta z / riemannZeta z) s :=
  ((zeta_analyticOnNhd s hs).deriv.continuousAt).div
    (zeta_analyticOnNhd s hs).continuousAt h0

/-- **A3.2, left line.** On `re s = -1/2`, `‖ζ'/ζ(s)‖ ≤ C log (2 + |im s|)`. -/
theorem zeta_logDeriv_left : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ,
    ‖deriv riemannZeta (-1 / 2 + v * I) / riemannZeta (-1 / 2 + v * I)‖ ≤
      C * Real.log (2 + |v|) := by
  obtain ⟨α, β, hα, hβ, hloc⟩ := zeta_local
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the compact part `|v| ≤ 4`
  have hcont : ContinuousOn
      (fun v : ℝ => deriv riemannZeta (-1 / 2 + v * I) / riemannZeta (-1 / 2 + v * I))
      (Icc (-4) 4) := by
    intro v _
    have hne1 : (-1 / 2 + v * I : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    exact ((logDeriv_continuousAt hne1 (zeta_ne_zero_left v)).comp (x := v)
      (f := fun v : ℝ => (-1 / 2 + v * I : ℂ)) (by fun_prop)).continuousWithinAt
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨3 * (α / Real.log 2 + β) + max C₂ 0 / Real.log 2, by positivity, fun v => ?_⟩
  have hlv : Real.log 2 ≤ Real.log (2 + |v|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg v])
  have hlv0 : 0 < Real.log (2 + |v|) := hl2.trans_le hlv
  have hA : 0 ≤ 3 * (α / Real.log 2 + β) * Real.log (2 + |v|) := by positivity
  by_cases hv : |v| ≤ 4
  · have h1 := hC₂ v (abs_le.mp hv)
    have h2 : max C₂ 0 ≤ max C₂ 0 / Real.log 2 * Real.log (2 + |v|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlv (le_max_right _ _)
    calc _ ≤ C₂ := h1
      _ ≤ max C₂ 0 := le_max_left _ _
      _ ≤ _ := by nlinarith
  · push_neg at hv
    obtain ⟨Z, hZ, -, hN, hbd⟩ := hloc v hv.le
    set s : ℂ := -1 / 2 + v * I with hs
    have hsc : ‖s - (2 + v * I)‖ ≤ 51 / 20 := by
      rw [hs, show (-1 / 2 + v * I : ℂ) - (2 + v * I) = -(5 / 2) by ring, norm_neg]
      norm_num
    have h1 := hbd s hsc (zeta_ne_zero_left v)
    have hsum : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)‖ ≤
        2 * ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
      obtain ⟨hre, -⟩ := disc_zero_facts hv.le (hZ ρ hρ).1 (hZ ρ hρ).2
      have hdist : 1 / 2 ≤ ‖s - ρ‖ := by
        have hre' : (s - ρ).re = -1 / 2 - ρ.re := by rw [hs]; simp
        have := abs_re_le_norm (s - ρ)
        rw [hre', abs_of_neg (by linarith)] at this
        linarith
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith)]
      nlinarith [(analyticOrderNatAt riemannZeta ρ).cast_nonneg (α := ℝ)]
    have hL : Real.log (1 + |v|) ≤ Real.log (2 + |v|) :=
      Real.log_le_log (by linarith [abs_nonneg v]) (by linarith)
    have hα : α ≤ α / Real.log 2 * Real.log (2 + |v|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlv hα
    have key : ‖deriv riemannZeta s / riemannZeta s‖ ≤
        (α + β * Real.log (1 + |v|)) + 2 * (α + β * Real.log (1 + |v|)) := by
      calc ‖deriv riemannZeta s / riemannZeta s‖ ≤
          ‖deriv riemannZeta s / riemannZeta s -
            ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)‖ +
          ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by linarith
    have hmax : 0 ≤ max C₂ 0 / Real.log 2 * Real.log (2 + |v|) := by positivity
    nlinarith

/-- Pigeonhole: among `k + 2` equally spaced points of `[a, a + 1]`, one is at distance at least
`1/(2(k+1))` from each of `k` given reals. -/
theorem exists_far_point (a : ℝ) (Y : Finset ℝ) :
    ∃ j ∈ Finset.range (Y.card + 2), ∀ y ∈ Y,
      1 / (2 * (Y.card + 1)) ≤ |a + j / (Y.card + 1) - y| := by
  set k := Y.card
  have hk : (0 : ℝ) < k + 1 := by positivity
  by_contra hcon
  push_neg at hcon
  choose! f hfY hf using hcon
  obtain ⟨i, hi, j, hj, hij, hfij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp [k]) (fun x hx => hfY x hx)
  have h1 := hf i hi
  have h2 := hf j hj
  rw [hfij] at h1
  have hsep : 1 / (k + 1) ≤ |(a + i / (k + 1) - f j) - (a + j / (k + 1) - f j)| := by
    rw [show (a + i / (k + 1) - f j) - (a + j / (k + 1) - f j) = ((i : ℝ) - j) / (k + 1) by ring,
      abs_div, abs_of_pos hk, div_le_div_iff_of_pos_right hk]
    have : (i : ℤ) ≠ j := by exact_mod_cast hij
    have h3 : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.mpr this)
    exact_mod_cast h3
  have htri := abs_sub (a + i / (k + 1) - f j) (a + j / (k + 1) - f j)
  have : (1 : ℝ) / (k + 1) = 2 * (1 / (2 * ((k : ℝ) + 1))) := by field_simp
  linarith

/-- The arithmetic at the end of `zeta_logDeriv_heights`. -/
theorem heights_arith {α β L N k M : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL1 : 1 ≤ L)
    (hN : N ≤ α + β * L) (hN0 : 0 ≤ N) (hkN : k ≤ N)
    (hM : M ≤ (α + β * L) + 2 * (k + 1) * N) :
    M ≤ ((α + β) + 2 * ((α + β) + 1) * (α + β)) * L ^ 2 := by
  set γ := α + β with hγdef
  have hγ : 0 ≤ γ := add_nonneg hα hβ
  have hαL : α + β * L ≤ γ * L := by
    have : α ≤ α * L := le_mul_of_one_le_right hα hL1
    rw [hγdef, add_mul]; linarith
  have hNL : N ≤ γ * L := hN.trans hαL
  have hk1 : k + 1 ≤ (γ + 1) * L := by nlinarith
  have hprod : (k + 1) * N ≤ (γ + 1) * L * (γ * L) :=
    mul_le_mul hk1 hNL hN0 (by nlinarith)
  have hLL : L ≤ L ^ 2 := by nlinarith
  have h3 : γ * L ≤ γ * L ^ 2 := mul_le_mul_of_nonneg_left hLL hγ
  nlinarith

/-- **A3.2, horizontal segments.** For `|T₀| ≥ 5` there is a height `T` with `|T - T₀| ≤ 1/2`
such that ζ has no zeros on the segment `-1/2 ≤ re s ≤ 2`, `im s = T`, and
`‖ζ'/ζ‖ ≤ C log² (1 + |T₀|)` there. -/
theorem zeta_logDeriv_heights : ∃ C : ℝ, 0 ≤ C ∧ ∀ T₀ : ℝ, 5 ≤ |T₀| → ∃ T : ℝ,
    |T - T₀| ≤ 1 / 2 ∧ ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 2 →
      riemannZeta (σ + T * I) ≠ 0 ∧
      ‖deriv riemannZeta (σ + T * I) / riemannZeta (σ + T * I)‖ ≤
        C * Real.log (1 + |T₀|) ^ 2 := by
  obtain ⟨α, β, hα, hβ, hloc⟩ := zeta_local
  set γ := α + β with hγdef
  refine ⟨γ + 2 * (γ + 1) * γ, by positivity, fun T₀ hT₀ => ?_⟩
  obtain ⟨Z, hZ, hZall, hN, hbd⟩ := hloc T₀ (by linarith)
  set N := ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) with hNdef
  set L := Real.log (1 + |T₀|) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith [abs_nonneg T₀])]
    have := Real.exp_one_lt_d9
    linarith
  -- choose the height
  set Y := Z.image Complex.im
  obtain ⟨j, hj, hfar⟩ := exists_far_point (T₀ - 1 / 2) Y
  set k := Y.card
  set T := T₀ - 1 / 2 + j / (k + 1) with hT
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hjk : (j : ℝ) ≤ k + 1 := by
    have := Finset.mem_range.mp hj; exact_mod_cast Nat.lt_succ_iff.mp this
  have hj01 : 0 ≤ (j : ℝ) / (k + 1) ∧ (j : ℝ) / (k + 1) ≤ 1 :=
    ⟨by positivity, (div_le_one hk).mpr hjk⟩
  have hTT : |T - T₀| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [hj01.1, hj01.2]
  -- the count of zeros is at most their multiplicity
  have hcard : (Z.card : ℝ) ≤ N := by
    rw [hNdef, Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun ρ hρ => by
      exact_mod_cast (disc_zero_facts (by linarith) (hZ ρ hρ).1 (hZ ρ hρ).2).2
  have hkN : (k : ℝ) ≤ N := (by exact_mod_cast Finset.card_image_le : (k : ℝ) ≤ Z.card).trans hcard
  have hN0 : 0 ≤ N := by rw [hNdef]; positivity
  refine ⟨T, hTT, fun σ hσ1 hσ2 => ?_⟩
  set s : ℂ := σ + T * I with hs
  have hsc : ‖s - (2 + T₀ * I)‖ ≤ 51 / 20 := by
    have hsq : ‖s - (2 + T₀ * I)‖ ^ 2 = (σ - 2) ^ 2 + (T - T₀) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [hs]; ring
    have h1 : (T - T₀) ^ 2 ≤ 1 / 4 := by
      have := abs_le.mp hTT; nlinarith
    have h2 : (σ - 2) ^ 2 ≤ 25 / 4 := by nlinarith
    nlinarith [norm_nonneg (s - (2 + T₀ * I))]
  have hdist : ∀ ρ ∈ Z, 1 / (2 * (k + 1)) ≤ ‖s - ρ‖ := by
    intro ρ hρ
    have h1 := hfar ρ.im (Finset.mem_image_of_mem _ hρ)
    have h2 := abs_im_le_norm (s - ρ)
    have h3 : (s - ρ).im = T - ρ.im := by simp [hs]
    rw [h3] at h2
    linarith
  have hδ : 0 < 1 / (2 * ((k : ℝ) + 1)) := by positivity
  have hs0 : riemannZeta s ≠ 0 := by
    intro h0
    have hsZ := hZall s (by linarith) h0
    have := hdist s hsZ
    rw [sub_self, norm_zero] at this
    linarith
  refine ⟨hs0, ?_⟩
  have h1 := hbd s hsc hs0
  have hsum : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)‖ ≤
      2 * (k + 1) * N := by
    rw [hNdef, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
    rw [norm_div, Complex.norm_natCast]
    have hd := hdist ρ hρ
    have hpos : 0 < ‖s - ρ‖ := hδ.trans_le hd
    rw [div_le_iff₀ hpos]
    have hn0 := (analyticOrderNatAt riemannZeta ρ).cast_nonneg (α := ℝ)
    have : 1 ≤ 2 * (k + 1) * ‖s - ρ‖ := by
      rw [div_le_iff₀ (by positivity)] at hd; linarith
    nlinarith
  have hmain : ‖deriv riemannZeta s / riemannZeta s‖ ≤ (α + β * L) + 2 * (k + 1) * N := by
    calc ‖deriv riemannZeta s / riemannZeta s‖ ≤
        ‖deriv riemannZeta s / riemannZeta s -
          ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)‖ +
        ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith
  exact heights_arith hα hβ hL1 hN hN0 hkN hmain

end Theorem11.LogDeriv

#print axioms Theorem11.LogDeriv.borel_caratheodory
#print axioms Theorem11.LogDeriv.factor_zeros
#print axioms Theorem11.LogDeriv.landau
#print axioms Theorem11.LogDeriv.zeta_disc_bound
#print axioms Theorem11.LogDeriv.zeta_disc_zeros
#print axioms Theorem11.LogDeriv.zeta_local
#print axioms Theorem11.LogDeriv.zeta_logDeriv_left
#print axioms Theorem11.LogDeriv.zeta_logDeriv_heights
