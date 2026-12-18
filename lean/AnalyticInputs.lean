import ArithmeticGrowth
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-! Analytic inputs A1–A3 for `ContourData`.

A1 is proved here unconditionally: every nontrivial zero lies in the open
critical strip, and the actual order of vanishing of ζ at each zero is a
positive natural number. `contour_of_inputs` then reduces `ContourData` for
the actual multiplicities to the two remaining inputs, A2 (`Mass`) and A3
(the contour remainder). -/
noncomputable section
open Set Filter Complex
open scoped Topology Real
namespace Theorem11.Energy

/-! ### A1. The open critical strip -/

/-- No zero with real part at most zero other than the trivial zeros. -/
theorem zero_re_pos {s : ℂ} (hz : riemannZeta s = 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re := by
  by_contra hle
  push_neg at hle
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  have hw : ∀ n : ℕ, (1 - s) ≠ -n := by
    intro n h
    have h' := congrArg Complex.re h
    simp at h'
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hw1 : (1 - s) ≠ 1 := by
    intro h
    apply hs0
    linear_combination -h
  have fe := riemannZeta_one_sub hw hw1
  rw [sub_sub_cancel, hz] at fe
  have hζ : riemannZeta (1 - s) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  have hG : Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hw
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp : (2 * (π : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    push_neg
    intro h
    exact absurd h (mul_ne_zero two_ne_zero hpi)
  have hc : Complex.cos (π * (1 - s) / 2) = 0 := by
    have h0 := fe.symm
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h0
    tauto
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
  have hs : s = -2 * k := by
    have h2 : (π : ℂ) * (1 - s) = π * (2 * k + 1) := by linear_combination 2 * hk
    have h3 := mul_left_cancel₀ hpi h2
    linear_combination -h3
  have hre : s.re = -2 * k := by rw [hs]; simp
  have hk0 : (0 : ℤ) ≤ k := by
    have : (0 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hk1 : k ≠ 0 := by
    rintro rfl
    apply hs0
    simpa using hs
  apply htriv
  refine ⟨(k - 1).toNat, ?_⟩
  have hnat : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
  have hcast : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
    have h := congrArg (fun z : ℤ => (z : ℂ)) hnat
    push_cast at h
    exact h
  rw [hs, hcast]
  ring

/-- Mathlib's nonvanishing on `1 ≤ re s` gives the upper edge of the strip. -/
theorem zero_re_lt_one {s : ℂ} (hz : riemannZeta s = 0) : s.re < 1 := by
  by_contra h
  push_neg at h
  exact riemannZeta_ne_zero_of_one_le_re h hz

/-- **A1, strip.** Every nontrivial zero satisfies `0 < re s < 1`. -/
theorem strip : Strip := fun s =>
  ⟨zero_re_pos s.property.1 s.property.2.1, zero_re_lt_one s.property.1⟩

/-! ### A1. Actual multiplicities -/

/-- The actual multiplicity: the order of vanishing of ζ at the zero. -/
def zeroMult (s : ZeroPoint) : ℕ := analyticOrderNatAt riemannZeta s.val

theorem zeta_analyticOnNhd : AnalyticOnNhd ℂ riemannZeta {1}ᶜ :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
    isOpen_compl_singleton

theorem compl_one_preconnected : IsPreconnected ({1}ᶜ : Set ℂ) := by
  refine (isConnected_compl_singleton_of_one_lt_rank ?_ 1).isPreconnected
  rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
  norm_num

/-- ζ does not vanish identically near any point other than the pole. -/
theorem zeta_order_ne_top {s : ℂ} (hs : s ≠ 1) : analyticOrderAt riemannZeta s ≠ ⊤ := by
  have h2 : analyticOrderAt riemannZeta 2 ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr
      (Or.inr (riemannZeta_ne_zero_of_one_lt_re (by norm_num)))]
    exact ENat.zero_ne_top
  exact zeta_analyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    compl_one_preconnected (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)) hs h2

/-- **A1, multiplicities.** Every actual multiplicity is positive. -/
theorem zeroMult_pos (s : ZeroPoint) : 0 < zeroMult s := by
  have hne : analyticOrderAt riemannZeta s.val ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨zeta_analyticOnNhd _ s.property.2.2, s.property.1⟩
  have htop := zeta_order_ne_top s.property.2.2
  refine Nat.pos_of_ne_zero fun h => ?_
  rcases ENat.toNat_eq_zero.mp h with h | h
  · exact hne h
  · exact htop h

/-- The multiplicity is the exact order: ζ factors as `(z - s)^m g(z)` near
the zero with `g` analytic and `g s ≠ 0`. -/
theorem zeroMult_spec (s : ZeroPoint) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g s.val ∧ g s.val ≠ 0 ∧
      ∀ᶠ z in 𝓝 s.val, riemannZeta z = (z - s.val) ^ zeroMult s * g z :=
  ((zeta_analyticOnNhd _ s.property.2.2).analyticOrderNatAt_eq_iff
    (zeta_order_ne_top s.property.2.2)).mp rfl

/-! ### A2.1. A lower bound on the line `re s = 2` -/

/-- The constant in the lower bound is positive, since `π² < 12`. -/
theorem zeta_lower_const_pos : 0 < 2 - π ^ 2 / 6 := by
  nlinarith [Real.pi_pos, Real.pi_lt_d2]

/-- **A2.1.** For `re s ≥ 2`, `|ζ(s)| ≥ 2 - ζ(2) = 2 - π²/6 > 0`.
The Dirichlet series gives `|ζ(s) - 1| ≤ ∑_{n ≥ 2} n^{-2} = π²/6 - 1`. -/
theorem zeta_lower_bound {s : ℂ} (hs : 2 ≤ s.re) : 2 - π ^ 2 / 6 ≤ ‖riemannZeta s‖ := by
  let f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s
  let g : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 2
  have hnorm : ∀ n : ℕ, ‖f n‖ ≤ g n := by
    intro n
    have hc : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    simp only [f, g]
    rw [hc, norm_div, norm_one, norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
      (by push_cast; exact hs)
  have hg : HasSum g (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa [g, Finset.sum_range_one] using h
  have hf : Summable f := Summable.of_norm_bounded hg.summable hnorm
  have htail : ‖∑' n, f (n + 1)‖ ≤ π ^ 2 / 6 - 1 := by
    have h := (hasSum_nat_add_iff' 1).mpr hg
    have h0 : (∑ i ∈ Finset.range 1, g i) = 1 := by simp [g]
    rw [h0] at h
    exact tsum_of_norm_bounded h (fun n => hnorm (n + 1))
  have hz : riemannZeta s = 1 + ∑' n, f (n + 1) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith), hf.tsum_eq_zero_add]
    simp [f]
  rw [hz]
  have := norm_sub_norm_le (1 : ℂ) (-(∑' n, f (n + 1)))
  rw [sub_neg_eq_add, norm_neg, norm_one] at this
  linarith

/-- A2.1 in the form used for Jensen's formula: ζ has no zeros on `re s ≥ 2`
and is bounded below there by a fixed positive constant. -/
theorem zeta_lower_pos {s : ℂ} (hs : 2 ≤ s.re) : 0 < ‖riemannZeta s‖ :=
  zeta_lower_const_pos.trans_le (zeta_lower_bound hs)

/-! ### Reduction of `ContourData` to A2 and A3 -/

/-- With A1 proved, `ContourData` for the actual multiplicities needs only
the summability A2 and the contour remainder A3. -/
theorem contour_of_inputs {h : ℝ} (hh : 0 < h)
    (hmass : Mass center zeroMult)
    (htail : Controlled h (discrepancy h - signal h zeroMult)) :
    ContourData h zeroMult :=
  ⟨hh, strip, zeroMult_pos, hmass, htail⟩

end Theorem11.Energy

#print axioms Theorem11.Energy.strip
#print axioms Theorem11.Energy.zeroMult_pos
#print axioms Theorem11.Energy.zeroMult_spec
#print axioms Theorem11.Energy.contour_of_inputs
#print axioms Theorem11.Energy.zeta_lower_bound
#print axioms Theorem11.Energy.zeta_lower_pos
