import StandingLock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The two individual residue tests for the midpoint and first node.
The equivalence at the end does not assume either test. -/
noncomputable section
open Real Filter
open scoped ComplexConjugate Topology
namespace Theorem11.CenteredWave

def displacement (w : ℂ) := Real.sinh (4*(w.re-1/2))
def phaseSine (w : ℂ) := Real.sin (4*w.im)

theorem standing_components (w : ℂ) :
    (stand w 4).re = Real.cosh (4*(w.re-1/2)) * Real.cos (4*w.im) ∧
    (stand w 4).im = displacement w * phaseSine w := by
  have he : (w-1/2)*((4:ℝ):ℂ) =
      ((4*(w.re-1/2):ℝ):ℂ) + ((4*w.im:ℝ):ℂ)*Complex.I := by
    push_cast
    linear_combination -4 * (Complex.re_add_im w)
  rw [stand, he, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [displacement, phaseSine, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, zero_add, add_zero, sub_zero]
  exact ⟨trivial, trivial⟩

theorem standing_size (w : ℂ) :
    ‖stand w 4‖^2 = 1 + displacement w ^ 2 - phaseSine w ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, (standing_components w).1,
    (standing_components w).2, ← sq, ← sq, mul_pow, mul_pow]
  unfold displacement phaseSine
  rw [show Real.cosh (4*(w.re-1/2))^2 = 1 + Real.sinh (4*(w.re-1/2))^2 by
    linarith [Real.cosh_sq_sub_sinh_sq (4*(w.re-1/2))],
    show Real.cos (4*w.im)^2 = 1 - Real.sin (4*w.im)^2 by
      linarith [Real.cos_sq_add_sin_sq (4*w.im)]]
  ring

structure PairAt (w p q : ℂ) : Prop where
  mid : ResidueLimit (density (π/2) 0) w p
  node : ResidueLimit (density (π/2) 4) w q

theorem actual_pair (i : Energy.ZeroPoint) : ∃ p q, PairAt i.val p q := by
  have hw := strip_zero_xi (Energy.strip i).1 i.property.1 i.property.2.2
  obtain ⟨p,_,h0,h4⟩ := residue_pair hw
  exact ⟨p,_,h0,h4⟩

variable {w p q : ℂ}

theorem pair_values (hw : entireXi w = 0) (h : PairAt w p q) :
    p ≠ 0 ∧ q = p * stand w 4 := by
  obtain ⟨a,ha,h0,h4⟩ := residue_pair hw
  have he : p = a := tendsto_nhds_unique h.mid h0
  rw [he]
  exact ⟨ha,tendsto_nhds_unique h.node h4⟩

theorem phase_exact (hw : entireXi w = 0) (h : PairAt w p q) :
    (q * conj p).im = ‖p‖^2 * (displacement w * phaseSine w) := by
  rw [(pair_values hw h).2, mul_right_comm, Complex.mul_conj,
    Complex.im_ofReal_mul, Complex.normSq_eq_norm_sq, (standing_components w).2]

theorem size_exact (hw : entireXi w = 0) (h : PairAt w p q) :
    ‖q‖^2 - ‖p‖^2 = ‖p‖^2 * (displacement w ^ 2 - phaseSine w ^ 2) := by
  rw [(pair_values hw h).2, norm_mul, mul_pow, standing_size]
  ring

theorem phase_test (hw : entireXi w = 0) (h : PairAt w p q) :
    (q * conj p).im = 0 ↔ w.re = 1/2 ∨ ∃ k : ℤ, k*π = 4*w.im := by
  have hp := norm_ne_zero_iff.mpr (pair_values hw h).1
  rw [phase_exact hw h, mul_eq_zero, or_iff_right (pow_ne_zero 2 hp),
    mul_eq_zero, displacement, Real.sinh_eq_zero, mul_eq_zero,
    or_iff_right (by norm_num : (4:ℝ) ≠ 0), sub_eq_zero, phaseSine, Real.sin_eq_zero_iff]

theorem size_test (hw : entireXi w = 0) (h : PairAt w p q) :
    ‖q‖ ≤ ‖p‖ ↔ |displacement w| ≤ |phaseSine w| := by
  have hp := norm_pos_iff.mpr (pair_values hw h).1
  have hs : ‖q‖ ≤ ‖p‖ ↔ ‖q‖^2 ≤ ‖p‖^2 := by
    constructor <;> intro he <;> nlinarith [norm_nonneg q]
  rw [hs, ← sub_nonpos, size_exact hw h, ← mul_zero (‖p‖^2),
    mul_le_mul_iff_right₀ (sq_pos_of_pos hp), sub_nonpos, sq_le_sq]

theorem off_line_gap (hw : entireXi w = 0) (h : PairAt w p q) :
    ‖p‖^2 * displacement w ^ 2 / 2 ≤ |(q * conj p).im| ∨
    ‖p‖^2 * displacement w ^ 2 / 2 ≤ ‖q‖^2 - ‖p‖^2 := by
  rw [phase_exact hw h, size_exact hw h, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
  by_cases he : |displacement w| / 2 ≤ |phaseSine w|
  · left
    have hh := mul_le_mul_of_nonneg_left he (abs_nonneg (displacement w))
    have hb : displacement w ^ 2 / 2 ≤ |displacement w| * |phaseSine w| := by
      nlinarith [sq_abs (displacement w)]
    linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg ‖p‖)]
  · right
    have hh := mul_self_le_mul_self (abs_nonneg (phaseSine w)) (le_of_not_ge he)
    have hb : displacement w ^ 2 / 2 ≤ displacement w ^ 2 - phaseSine w ^ 2 := by
      nlinarith [sq_abs (displacement w), sq_abs (phaseSine w), sq_nonneg (displacement w)]
    linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg ‖p‖)]

/-- No phase resonance can hide a nonzero displacement from both tests. -/
theorem two_tests (hw : entireXi w = 0) (h : PairAt w p q) :
    (q * conj p).im = 0 ∧ ‖q‖ ≤ ‖p‖ ↔ w.re = 1/2 := by
  have hp := norm_ne_zero_iff.mpr (pair_values hw h).1
  have hd : displacement w = 0 ↔ w.re = 1/2 := by
    rw [displacement, Real.sinh_eq_zero, mul_eq_zero,
      or_iff_right (by norm_num : (4:ℝ) ≠ 0), sub_eq_zero]
  rw [phase_exact hw h, mul_eq_zero, or_iff_right (pow_ne_zero 2 hp),
    mul_eq_zero, size_test hw h, ← hd]
  constructor
  · rintro ⟨hd'|hs,hle⟩
    · exact hd'
    · simpa [hs] using hle
  · intro h0
    simp [h0]

theorem rh_iff_two_tests : RiemannHypothesis ↔
    ∀ i : Energy.ZeroPoint, ∀ p q : ℂ, PairAt i.val p q →
      (q * conj p).im = 0 ∧ ‖q‖ ≤ ‖p‖ := by
  have hx (i : Energy.ZeroPoint) : entireXi i.val = 0 :=
    strip_zero_xi (Energy.strip i).1 i.property.1 i.property.2.2
  constructor
  · intro rh i p q h
    exact (two_tests (hx i) h).mpr (rh _ i.property.1 i.property.2.1 i.property.2.2)
  · intro h s hz hn h1
    let i : Energy.ZeroPoint := ⟨s,hz,hn,h1⟩
    obtain ⟨p,q,hp⟩ := actual_pair i
    exact (two_tests (hx i) hp).mp (h i p q hp)

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.actual_pair
#print axioms Theorem11.CenteredWave.phase_exact
#print axioms Theorem11.CenteredWave.size_exact
#print axioms Theorem11.CenteredWave.phase_test
#print axioms Theorem11.CenteredWave.size_test
#print axioms Theorem11.CenteredWave.off_line_gap
#print axioms Theorem11.CenteredWave.rh_iff_two_tests
