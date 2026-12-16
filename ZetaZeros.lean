import AnalyticInputs
import ZetaGrowth
import Mathlib.Analysis.Complex.JensenFormula

/-! A2.3: the local zero count.

Jensen's formula on the disc of radius `11/4` around `c = 2 + iT`, with the lower bound
A2.1 at the centre and the growth bound A2.2 on the circle, shows that the zeros of ζ in
`0 ≤ re s ≤ 1`, `|im s - T| ≤ 1` number at most `A + B log(1 + |T|)`, counted with
multiplicity, once `|T| ≥ 4`. -/
noncomputable section
open Set Filter Complex Metric
open scoped Topology Real
namespace Theorem11.Zeros

open Theorem11.Energy Theorem11.Growth
open Real (circleAverage circleAverage_mono_on_of_le_circle)

/-- Real and imaginary parts of a point are within `‖x - c‖` of those of `c`. -/
theorem re_im_close {x c : ℂ} : |x.re - c.re| ≤ ‖x - c‖ ∧ |x.im - c.im| ≤ ‖x - c‖ :=
  ⟨by simpa using abs_re_le_norm (x - c), by simpa using abs_im_le_norm (x - c)⟩

/-- A point within `R` of `c` with `R < |im c|` is not the pole. -/
theorem ne_one_of_close {x c : ℂ} {R : ℝ} (hx : ‖x - c‖ ≤ R) (hR : R < |c.im|) : x ≠ 1 := by
  rintro rfl
  have h := (re_im_close (x := 1) (c := c)).2
  simp only [one_im, zero_sub, abs_neg] at h
  linarith

/-- Jensen's inequality for zeros: for an analytic `f` on the closed ball, nonvanishing at the
centre, the zeros inside the smaller radius `r` weighted by `log (R/r)` are bounded by the circle
average of `log ‖f‖` minus `log ‖f c‖`. -/
theorem jensen_count {f : ℂ → ℂ} {c : ℂ} {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) (F : Finset ℂ)
    (hF : ∀ u ∈ F, ‖u - c‖ ≤ r) :
    (∑ u ∈ F, (analyticOrderNatAt f u : ℝ)) * Real.log (R / r) ≤
      circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖ := by
  have hR : 0 < R := hr.trans_le hrR
  have habs : |R| = R := abs_of_pos hR
  have hmero : MeromorphicOn f (closedBall c |R|) := by
    rw [habs]; exact hf.meromorphicOn
  have hJ := MeromorphicOn.circleAverage_log_norm hR.ne' hmero
  rw [habs] at hJ
  set D := MeromorphicOn.divisor f (closedBall c R)
  -- the divisor is the analytic order inside the ball
  have hD : ∀ u ∈ closedBall c R, D u = (analyticOrderNatAt f u : ℤ) := by
    intro u hu
    have hfin : analyticOrderAt f u ≠ ⊤ := by
      intro htop
      have hc' : analyticOrderAt f c ≠ ⊤ := by
        rw [analyticOrderAt_eq_zero.mpr (Or.inr hc)]; exact ENat.zero_ne_top
      exact hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected
        (mem_closedBall_self hR.le) hu hc' htop
    rw [MeromorphicOn.divisor_apply hf.meromorphicOn hu, (hf u hu).meromorphicOrderAt_eq]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hn]
    simp only [analyticOrderNatAt, ← hn, ENat.toNat_coe, ENat.map_coe]
    exact WithTop.untop₀_coe _
  have hDc : D c = 0 := by
    rw [hD c (mem_closedBall_self hR.le)]
    simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hc)]
  have htrail : meromorphicTrailingCoeffAt f c = f c :=
    (hf c (mem_closedBall_self hR.le)).meromorphicTrailingCoeffAt_of_ne_zero hc
  rw [hDc, htrail] at hJ
  simp only [Int.cast_zero, zero_mul, add_zero] at hJ
  -- lower bound for the finite sum in Jensen's formula
  let g : ℂ → ℝ := fun u => (D u : ℝ) * Real.log (R * ‖c - u‖⁻¹)
  have hfs : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  have hgs : g.support ⊆ hfs.toFinset := by
    intro u hu
    simp only [Finite.coe_toFinset]
    intro h0
    apply hu
    simp [g, h0]
  have hg0 : ∀ u, 0 ≤ g u := by
    intro u
    by_cases hu : u ∈ closedBall c R
    · rw [show g u = (D u : ℝ) * Real.log (R * ‖c - u‖⁻¹) from rfl, hD u hu]
      refine mul_nonneg (by positivity) ?_
      rcases eq_or_ne ‖c - u‖ 0 with h | h
      · simp [h]
      · apply Real.log_nonneg
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hu
        rw [← div_eq_mul_inv, le_div_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))]
        linarith
    · have : D u = 0 := Function.locallyFinsuppWithin.apply_eq_zero_of_notMem D hu
      simp [g, this]
  have hsum : ∑ u ∈ F, (analyticOrderNatAt f u : ℝ) * Real.log (R / r) ≤ ∑ᶠ u, g u := by
    rw [finsum_eq_sum_of_support_subset g
      (hgs.trans (Finset.subset_union_left (s₂ := F)) : g.support ⊆ ↑(hfs.toFinset ∪ F))]
    refine (Finset.sum_le_sum fun u hu => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun u _ _ => hg0 u)
    have hu' : u ∈ closedBall c R := by
      rw [mem_closedBall, dist_eq_norm]; exact (hF u hu).trans hrR
    show (analyticOrderNatAt f u : ℝ) * Real.log (R / r) ≤ (D u : ℝ) * Real.log (R * ‖c - u‖⁻¹)
    rw [hD u hu']
    push_cast
    rcases Nat.eq_zero_or_pos (analyticOrderNatAt f u) with h0 | hpos
    · simp [h0]
    · have hcu : ‖c - u‖ ≠ 0 := by
        intro h
        have hu0 : u = c := by rw [norm_eq_zero, sub_eq_zero] at h; exact h.symm
        rw [hu0] at hpos
        simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hc)] at hpos
      have hcu' : 0 < ‖c - u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hcu)
      gcongr
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hR.le hcu' (by rw [norm_sub_rev]; exact hF u hu)
  rw [Finset.sum_mul]
  linarith [hsum, hJ]

/-- **A2.3.** Local zero count: there are constants `A` and `B` such that for `|T| ≥ 4` the zeros
of ζ with `0 ≤ re s ≤ 1` and `|im s - T| ≤ 1`, counted with multiplicity, total at most
`A + B log(1 + |T|)`. Any finite set of such points can be used. -/
theorem zero_count : ∃ A B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 4 ≤ |T| → ∀ F : Finset ℂ,
    (∀ u ∈ F, 0 ≤ u.re ∧ u.re ≤ 1 ∧ |u.im - T| ≤ 1) →
    ∑ u ∈ F, (analyticOrderNatAt riemannZeta u : ℝ) ≤ A + B * Real.log (1 + |T|) := by
  obtain ⟨C, hC, hgrowth⟩ := zeta_growth_strip
  set K := max C 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hL : 0 < Real.log (11 / 4 / (9 / 4)) := Real.log_pos (by norm_num)
  set m := 2 - π ^ 2 / 6 with hm
  have hm0 : 0 < m := zeta_lower_const_pos
  refine ⟨(Real.log K + Real.log 16 - Real.log m) / Real.log (11 / 4 / (9 / 4)),
    2 / Real.log (11 / 4 / (9 / 4)), by positivity, fun T hT F hF => ?_⟩
  set c : ℂ := 2 + T * I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hcim : c.im = T := by simp [hc]
  have hR : (11 / 4 : ℝ) < |c.im| := by rw [hcim]; linarith
  have han : AnalyticOnNhd ℂ riemannZeta (closedBall c (11 / 4)) :=
    zeta_analyticOnNhd.mono fun x hx => by
      rw [mem_closedBall, dist_eq_norm] at hx
      exact ne_one_of_close hx hR
  have hc0 : riemannZeta c ≠ 0 := norm_pos_iff.mp (zeta_lower_pos (by rw [hcre]))
  -- each point of `F` is within `9/4` of the centre
  have hFr : ∀ u ∈ F, ‖u - c‖ ≤ 9 / 4 := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hF u hu
    have hsq : ‖u - c‖ ^ 2 = (u.re - 2) ^ 2 + (u.im - T) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [hc]
      ring
    have h3' : (u.im - T) ^ 2 ≤ 1 := by
      have := abs_le.mp h3
      nlinarith
    nlinarith [norm_nonneg (u - c)]
  have hJ := jensen_count (by norm_num) (by norm_num) han hc0 F hFr
  -- the circle average
  set B := K * 16 * (1 + |T|) ^ 2 with hB
  have hB1 : 1 ≤ B := by
    have : 1 ≤ (1 + |T|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg T])
    rw [hB]; nlinarith
  have havg : circleAverage (fun z => Real.log ‖riemannZeta z‖) c (11 / 4) ≤ Real.log B := by
    apply circleAverage_mono_on_of_le_circle
    · apply circleIntegrable_log_norm_meromorphicOn
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 11 / 4)]
      exact fun x hx => han.meromorphicOn x (sphere_subset_closedBall hx)
    · intro x hx
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 11 / 4), mem_sphere, dist_eq_norm] at hx
      obtain ⟨hre, him⟩ := re_im_close (x := x) (c := c)
      rw [hx, hcre] at hre
      rw [hx, hcim] at him
      have hre' := abs_le.mp hre
      have him' := abs_le.mp him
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
      have hzB : ‖riemannZeta x‖ ≤ B := by
        refine hz.trans ?_
        have h0 : 0 ≤ 1 + |x.im| := by linarith [abs_nonneg x.im]
        have hsq : (1 + |x.im|) ^ 2 ≤ 16 * (1 + |T|) ^ 2 := by nlinarith
        calc C * (1 + |x.im|) ^ 2 ≤ K * (1 + |x.im|) ^ 2 := by
              gcongr; exact le_max_left _ _
          _ ≤ K * (16 * (1 + |T|) ^ 2) := by gcongr
          _ = B := by rw [hB]; ring
      rcases eq_or_lt_of_le (norm_nonneg (riemannZeta x)) with h0 | h0
      · rw [← h0, Real.log_zero]; exact Real.log_nonneg hB1
      · exact Real.log_le_log h0 hzB
  have hlogc : Real.log m ≤ Real.log ‖riemannZeta c‖ :=
    Real.log_le_log hm0 (zeta_lower_bound (by rw [hcre]))
  have hlogB : Real.log B = Real.log K + Real.log 16 + 2 * Real.log (1 + |T|) := by
    have h1 : (0 : ℝ) < 1 + |T| := by linarith [abs_nonneg T]
    rw [hB, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  have key : (∑ u ∈ F, (analyticOrderNatAt riemannZeta u : ℝ)) * Real.log (11 / 4 / (9 / 4)) ≤
      Real.log K + Real.log 16 - Real.log m + 2 * Real.log (1 + |T|) := by
    linarith
  have := (le_div_iff₀ hL).mpr key
  calc ∑ u ∈ F, (analyticOrderNatAt riemannZeta u : ℝ)
      ≤ (Real.log K + Real.log 16 - Real.log m + 2 * Real.log (1 + |T|)) /
          Real.log (11 / 4 / (9 / 4)) := this
    _ = _ := by ring

/-! ### A2.4. Summability of the zero mass -/

/-- On a set where `f` is analytic and of finite order, the divisor is the analytic order. -/
theorem divisor_eq_order {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) {u : ℂ} (hu : u ∈ U)
    (hfin : analyticOrderAt f u ≠ ⊤) :
    MeromorphicOn.divisor f U u = (analyticOrderNatAt f u : ℤ) := by
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn hu, (hf u hu).meromorphicOrderAt_eq]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn]
  simp only [analyticOrderNatAt, ← hn, ENat.toNat_coe, ENat.map_coe]
  exact WithTop.untop₀_coe _

/-- Low zeros: the zeros with `|im| < 4` have bounded total multiplicity. -/
theorem low_zeros_bound : ∃ M₀ : ℝ, ∀ F : Finset ZeroPoint, (∀ i ∈ F, |i.val.im| < 4) →
    ∑ i ∈ F, (zeroMult i : ℝ) ≤ M₀ := by
  -- no zeros near the pole
  have hev : ∀ᶠ s in 𝓝[≠] (1 : ℂ), riemannZeta s ≠ 0 :=
    (riemannZeta_residue_one.eventually_ne one_ne_zero).mono fun s hs =>
      right_ne_zero_of_mul hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set K : Set ℂ := closedBall ((1 : ℂ) / 2) 5 ∩ (ball 1 ε)ᶜ with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  have han : AnalyticOnNhd ℂ riemannZeta K := zeta_analyticOnNhd.mono fun x hx => by
    rintro rfl
    exact hx.2 (mem_ball_self hε)
  set D := MeromorphicOn.divisor riemannZeta K
  have hfs : D.support.Finite := D.finiteSupport hKc
  refine ⟨∑ u ∈ hfs.toFinset, (D u : ℝ), fun F hF => ?_⟩
  have hDnn : ∀ u, (0 : ℝ) ≤ D u := by
    intro u
    by_cases hu : u ∈ K
    · rw [divisor_eq_order han hu (zeta_order_ne_top fun h => hu.2 (h ▸ mem_ball_self hε))]
      positivity
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem D hu]; simp
  have hmemK : ∀ i ∈ F, i.val ∈ K := by
    intro i hi
    refine ⟨?_, fun hb => ?_⟩
    · obtain ⟨h1, h2⟩ := strip i
      have h3 := abs_lt.mp (hF i hi)
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖i.val - 1 / 2‖ ^ 2 = (i.val.re - 1 / 2) ^ 2 + i.val.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      nlinarith [norm_nonneg (i.val - 1 / 2)]
    · exact hball ⟨hb, i.property.2.2⟩ i.property.1
  have hD : ∀ i ∈ F, D i.val = (zeroMult i : ℤ) := fun i hi =>
    divisor_eq_order han (hmemK i hi) (zeta_order_ne_top i.property.2.2)
  calc ∑ i ∈ F, (zeroMult i : ℝ) = ∑ u ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩, (D u : ℝ) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [hD i hi]
    _ ≤ ∑ u ∈ hfs.toFinset, (D u : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => hDnn u
        intro u hu
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
        rw [Finite.mem_toFinset, Function.mem_support]
        simp only [Function.Embedding.coeFn_mk]
        rw [hD i hi]
        exact_mod_cast (zeroMult_pos i).ne'

/-- High bands: for `k ≥ 4` the zeros with `⌊|im|⌋ = k` have total multiplicity at most
`2 (A + B log (k + 2))`. -/
theorem band_bound : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ k : ℕ, 4 ≤ k → ∀ F : Finset ZeroPoint,
    (∀ i ∈ F, ⌊|i.val.im|⌋₊ = k) → ∑ i ∈ F, (zeroMult i : ℝ) ≤ 2 * (A + B * Real.log (k + 2)) := by
  obtain ⟨A, B, hB, h⟩ := zero_count
  refine ⟨max A 0, B, le_max_right _ _, hB, fun k hk F hF => ?_⟩
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : Real.log (1 + |(k : ℝ) + 1 / 2|) ≤ Real.log (k + 2) := by
    rw [abs_of_pos (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hlog' : Real.log (1 + |-((k : ℝ) + 1 / 2)|) ≤ Real.log (k + 2) := by
    rwa [abs_neg]
  have hfl : ∀ i ∈ F, (k : ℝ) ≤ |i.val.im| ∧ |i.val.im| < k + 1 := fun i hi =>
    (Nat.floor_eq_iff (abs_nonneg _)).mp (hF i hi)
  have half : ∀ (T : ℝ), 4 ≤ |T| → Real.log (1 + |T|) ≤ Real.log (k + 2) →
      ∀ G : Finset ZeroPoint, (∀ i ∈ G, |i.val.im - T| ≤ 1) →
      ∑ i ∈ G, (zeroMult i : ℝ) ≤ max A 0 + B * Real.log (k + 2) := by
    intro T hT hTl G hG
    have := h T hT (G.map ⟨Subtype.val, Subtype.val_injective⟩) (by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨h1, h2⟩ := strip i
      exact ⟨h1.le, h2.le, hG i hi⟩)
    rw [Finset.sum_map] at this
    calc ∑ i ∈ G, (zeroMult i : ℝ) = ∑ i ∈ G, (analyticOrderNatAt riemannZeta i.val : ℝ) := rfl
      _ ≤ A + B * Real.log (1 + |T|) := this
      _ ≤ max A 0 + B * Real.log (k + 2) := by
          gcongr
          exact le_max_left _ _
  rw [← Finset.sum_filter_add_sum_filter_not F (fun i : ZeroPoint => 0 ≤ i.val.im)]
  have hpos := half ((k : ℝ) + 1 / 2) (by rw [abs_of_pos (by linarith)]; linarith) hlog
    (F.filter fun i : ZeroPoint => 0 ≤ i.val.im) (by
      intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨h1, h2⟩ := hfl i hi.1
      rw [abs_of_nonneg hi.2] at h1 h2
      rw [abs_le]; constructor <;> linarith)
  have hneg := half (-((k : ℝ) + 1 / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    hlog' (F.filter fun i : ZeroPoint => ¬ 0 ≤ i.val.im) (by
      intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨h1, h2⟩ := hfl i hi.1
      rw [abs_of_neg (lt_of_not_ge hi.2)] at h1 h2
      rw [abs_le]; constructor <;> linarith)
  linarith

/-- **A2.4.** The zero mass is summable: `∑_ρ m_ρ / max(1, |ρ - 1/2|)^2 < ∞`. -/
theorem mass : Mass center zeroMult := by
  obtain ⟨M₀, hM₀⟩ := low_zeros_bound
  obtain ⟨A, B, hA, hB, hband⟩ := band_bound
  let g : ℕ → ℝ := fun k => if 4 ≤ k then 2 * (A + B * Real.log (k + 2)) / (k : ℝ) ^ 2 else 0
  have hg0 : ∀ k, 0 ≤ g k := by
    intro k
    simp only [g]
    split_ifs with hk
    · have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
      have : 0 ≤ Real.log (k + 2) := Real.log_nonneg (by linarith)
      positivity
    · exact le_refl _
  have hgs : Summable g := by
    refine Summable.of_nonneg_of_le hg0 (fun k => ?_)
      ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left (2 * A + 8 * B))
    simp only [g]
    split_ifs with hk
    · have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
      have hk0 : (0 : ℝ) < k := by linarith
      set q := Real.sqrt k with hq
      have hq2 : q ^ 2 = k := Real.sq_sqrt hk0.le
      have hq0 : 2 ≤ q := by
        rw [hq, show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hk'
      have hpow : (k : ℝ) ^ ((3 : ℝ) / 2) = q ^ 3 := by
        rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hk0, Real.rpow_one,
          ← Real.sqrt_eq_rpow, ← hq, ← hq2]
        ring
      have hlog : Real.log (k + 2) ≤ 4 * q := by
        have h1 := Real.log_le_rpow_div (x := (k : ℝ) + 2) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
        rw [← Real.sqrt_eq_rpow] at h1
        have h2 : Real.sqrt ((k : ℝ) + 2) ≤ 2 * q := by
          rw [hq, show (2 : ℝ) * Real.sqrt k = Real.sqrt (4 * k) by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      rw [hpow, ← hq2]
      have hq3 : 0 < q ^ 3 := by positivity
      rw [div_le_iff₀ (by positivity), mul_assoc]
      have hsimp : (q ^ 3)⁻¹ * (q ^ 2) ^ 2 = q := by field_simp
      rw [hsimp]
      rw [← hq2] at hlog
      nlinarith [mul_le_mul_of_nonneg_left hlog hB]
    · positivity
  refine summable_of_sum_le (c := M₀ + ∑' k, g k) (fun i => by positivity) fun F => ?_
  set w : ZeroPoint → ℝ := fun i => (zeroMult i : ℝ) / max 1 ‖center i‖ ^ 2
  have hw0 : ∀ i, 0 ≤ w i := fun i => by positivity
  have hwm : ∀ i, w i ≤ zeroMult i := by
    intro i
    have h1 : 1 ≤ max 1 ‖center i‖ ^ 2 := one_le_pow₀ (le_max_left _ _)
    exact div_le_self (by positivity) h1
  have hwk : ∀ i, ∀ k : ℕ, 4 ≤ k → ⌊|i.val.im|⌋₊ = k → w i ≤ zeroMult i / (k : ℝ) ^ 2 := by
    intro i k hk hi
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hkim : (k : ℝ) ≤ |i.val.im| := hi ▸ Nat.floor_le (abs_nonneg _)
    have him : |i.val.im| ≤ ‖center i‖ := by
      have := abs_im_le_norm (center i)
      simpa [Theorem11.Energy.center] using this
    have hmax : (k : ℝ) ≤ max 1 ‖center i‖ := (hkim.trans him).trans (le_max_right _ _)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by linarith) hmax 2)
  change ∑ i ∈ F, w i ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not F (fun i : ZeroPoint => |i.val.im| < 4)]
  set H := F.filter fun i : ZeroPoint => ¬ |i.val.im| < 4
  have hlow : ∑ i ∈ F.filter (fun i : ZeroPoint => |i.val.im| < 4), w i ≤ M₀ :=
    (Finset.sum_le_sum fun i _ => hwm i).trans
      (hM₀ _ fun i hi => (Finset.mem_filter.mp hi).2)
  let κ : ZeroPoint → ℕ := fun i => ⌊|i.val.im|⌋₊
  have hκ4 : ∀ i ∈ H, 4 ≤ κ i := by
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    exact Nat.le_floor (by push_cast; linarith)
  have hhigh : ∑ i ∈ H, w i ≤ ∑' k, g k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := H.image κ)
      (fun i hi => Finset.mem_image_of_mem κ hi)]
    refine le_trans ?_ (hgs.sum_le_tsum (H.image κ) fun k _ => hg0 k)
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hk
    have hk4 := hκ4 i₀ hi₀
    have hk' : (0 : ℝ) < (κ i₀ : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ κ i₀ := by exact_mod_cast hk4
      positivity
    calc ∑ i ∈ H with κ i = κ i₀, w i
        ≤ ∑ i ∈ H with κ i = κ i₀, (zeroMult i : ℝ) / (κ i₀ : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i hi => hwk i (κ i₀) hk4 (Finset.mem_filter.mp hi).2
      _ = (∑ i ∈ H with κ i = κ i₀, (zeroMult i : ℝ)) / (κ i₀ : ℝ) ^ 2 := by
          rw [Finset.sum_div]
      _ ≤ 2 * (A + B * Real.log (κ i₀ + 2)) / (κ i₀ : ℝ) ^ 2 := by
          gcongr
          exact hband (κ i₀) hk4 _ fun i hi => (Finset.mem_filter.mp hi).2
      _ = g (κ i₀) := by simp [g, hk4]
  linarith

/-- With A1 and A2 proved, `ContourData` for the actual multiplicities needs only A3. -/
theorem contour_of_tail {h : ℝ} (hh : 0 < h)
    (htail : Controlled h (discrepancy h - signal h zeroMult)) : ContourData h zeroMult :=
  contour_of_inputs hh mass htail

end Theorem11.Zeros

#print axioms Theorem11.Zeros.jensen_count
#print axioms Theorem11.Zeros.zero_count
#print axioms Theorem11.Zeros.low_zeros_bound
#print axioms Theorem11.Zeros.band_bound
#print axioms Theorem11.Zeros.mass
#print axioms Theorem11.Zeros.contour_of_tail
