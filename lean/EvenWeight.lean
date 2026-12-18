import CotangentPhase
import Mathlib.Analysis.Real.Pi.Bounds

/-! The even profile as spectral weight. The estimates for the central segment
and the tails in EvenWeight.md are written proofs. -/
noncomputable section
open Real
namespace Theorem11.EvenWeight
open CotPhase

theorem odd_product (b : ℝ) (s : ℂ) :
    xiSlope (1-s) * W b (1-s) = -(xiSlope s * W b s) := by
  rw [xiSlope_reflect, (reflected b s).1, neg_mul]

theorem mode (b : ℝ) {w : ℂ} (hw : entireXi w = 0) (x : ℂ) :
    ∃ m : ℕ, 0 < m ∧
      ResidueLimit (fun s => xiSlope s * W b s * Complex.exp (Complex.I*s*x)) w
        (m * W b w * Complex.exp (Complex.I*w*x)) ∧
      (m : ℂ) * W b w * Complex.exp (Complex.I*w*x) ≠ 0 := by
  obtain ⟨m,hm,hl⟩ := xi_order_residue hw
  have hc : ContinuousAt (W b) w := by unfold W; fun_prop
  have he : ContinuousAt (fun s => Complex.exp (Complex.I*s*x)) w := by fun_prop
  have hn : W b w ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  exact ⟨m,hm,(hl.times hc).times he,mul_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hn) (Complex.exp_ne_zero _)⟩

def integrand (b : ℝ) (x s : ℂ) := xiSlope s * W b s * Complex.exp (Complex.I*s*x)

theorem paired_wave (b : ℝ) (x t : ℝ) :
    integrand b x (line t) + integrand b x (1-line t) =
      (xiSlope (line t) * W b (line t)) * Complex.exp (Complex.I*x/2) *
      ((Real.exp (-(t*x)) : ℂ) - Real.exp (t*x)) := by
  unfold integrand
  rw [odd_product, Complex.ofReal_exp, Complex.ofReal_exp]
  push_cast
  have hp : Complex.I*line t*x = Complex.I*x/2 - t*x := by
    unfold line
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  have hm : Complex.I*(1-line t)*x = Complex.I*x/2 + t*x := by
    rw [mul_sub, sub_mul, hp]; ring
  rw [hp,hm,sub_eq_add_neg (Complex.I*x/2),Complex.exp_add,Complex.exp_add]
  ring

lemma phase_sign {x : ℝ} (h : 7/4 ≤ x) (k : x ≤ 9/4) : cos x < -(1/16) := by
  have he := Real.mul_le_sin (x := x-π/2) (by linarith [Real.pi_lt_d2])
    (by linarith [Real.pi_gt_three])
  rw [Real.sin_sub_pi_div_two, div_mul_eq_mul_div] at he
  have hu : 1/16 < -cos x :=
    lt_of_lt_of_le ((lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d2])) he
  linarith

theorem first_pair_signs {S A B : ℝ} (hs : 0 < S)
    (ha : S/7000 ≤ A) (hb : S/7000 ≤ B) {p m : ℂ}
    (hp : ‖p - Complex.I * (A:ℂ)*Complex.exp (((9:ℝ)/4:ℝ)*Complex.I)‖ ≤ S/100000000)
    (hm : ‖m - (-Complex.I) * (B:ℂ)*Complex.exp ((-(7:ℝ)/4:ℝ)*Complex.I)‖ ≤ S/100000000) :
    p.im < -S/120000 ∧ S/120000 < m.im ∧ p ≠ m := by
  have hpi := (Complex.abs_im_le_norm _).trans hp
  have hmi := (Complex.abs_im_le_norm _).trans hm
  simp only [Complex.sub_im, mul_assoc, neg_mul, Complex.neg_im,
    Complex.mul_im, Complex.mul_re, Complex.I_im, Complex.I_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, zero_mul, one_mul,
    add_zero, zero_add, sub_zero, neg_div, Real.cos_neg, abs_le] at hpi hmi
  have hc : cos (9/4) < -(1/16) := phase_sign (by norm_num) le_rfl
  have hd : cos (7/4) < -(1/16) := phase_sign le_rfl (by norm_num)
  have h1 : p.im < -S/120000 := by
    linarith [mul_lt_mul_of_pos_left hc (show 0 < A by linarith)]
  have h2 : S/120000 < m.im := by
    linarith [mul_lt_mul_of_pos_left hd (show 0 < B by linarith)]
  exact ⟨h1,h2,fun h => by rw [h] at h1; linarith⟩

end Theorem11.EvenWeight
#print axioms Theorem11.EvenWeight.odd_product
#print axioms Theorem11.EvenWeight.mode
#print axioms Theorem11.EvenWeight.paired_wave
#print axioms Theorem11.EvenWeight.first_pair_signs
