import ZetaLean
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact projection identity and the finite part of the first-pair test.
The analytic bounds on the integrals are proved on paper in FirstPair.md. -/
noncomputable section
open Real MeasureTheory
namespace Theorem11.FirstPair

def wave (s : ℂ) (x : ℝ) := Complex.exp (Complex.I*s*x)

theorem odd_wave (s : ℂ) (u : ℝ) :
    (wave s (1/2+u) - wave s (1/2-u))/2 =
      Complex.I * wave s (1/2) * Complex.sin (s*u) := by
  unfold wave
  push_cast
  rw [Complex.sin]
  rw [show Complex.I*s*(1/2+u) = Complex.I*s*(1/2)+(s*u)*Complex.I by ring,
      show Complex.I*s*(1/2-u) = Complex.I*s*(1/2)+(-(s*u))*Complex.I by ring,
      Complex.exp_add, Complex.exp_add]
  field_simp
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

theorem projection (s F : ℝ → ℂ) (u : ℝ)
    (hp : Integrable (fun t => F t * wave (s t) (1/2+u)))
    (hm : Integrable (fun t => F t * wave (s t) (1/2-u))) :
    ((∫ t : ℝ, F t * wave (s t) (1/2+u)) -
     (∫ t : ℝ, F t * wave (s t) (1/2-u)))/2 =
    ∫ t : ℝ, F t * (Complex.I * wave (s t) (1/2) * Complex.sin (s t*u)) := by
  rw [← integral_sub hp hm, ← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  rw [← odd_wave]
  ring

theorem paired_lower (r t d : ℝ) (hr : 25 ≤ r) (ht : t^2 ≤ 16)
    (hd : d^2 ≤ 1/4) (h : 0 < (r-2*d^2-t^2)^2 + 4*d^2*(r-d^2)) :
    1/(16*r) ≤ (r-2*d^2-t^2)/((r-2*d^2-t^2)^2 + 4*d^2*(r-d^2)) := by
  rw [div_le_div_iff₀ (by linarith : 0 < 16*r) h]
  have he : (r-2*d^2-t^2)^2 + 4*d^2*(r-d^2) ≤ (r+t^2)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ r-d^2 by linarith) (sq_nonneg t)]
  have hb : (r+t^2)^2 ≤ (2*r)^2 := by gcongr; nlinarith
  have hl : r/4 ≤ r-2*d^2-t^2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ r by linarith)]

lemma sine_lower {x : ℝ} (h : 7/4 ≤ x) (k : x ≤ 9/4) : 1/2 < sin x := by
  have he := Real.mul_le_sin (x := π-x) (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_lt_d2])
  rw [Real.sin_pi_sub, div_mul_eq_mul_div] at he
  exact lt_of_lt_of_le ((lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])) he

lemma cosine_gap : 1/8 < cos (7/4) - cos (9/4) := by
  have he := Real.mul_le_sin (x := 1/4) (by norm_num) (by linarith [Real.pi_gt_three])
  rw [div_mul_eq_mul_div] at he
  have ht : 1/8 < sin (1/4) :=
    lt_of_lt_of_le ((lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d2])) he
  have hu : 1/2 < sin 2 := sine_lower (by norm_num) (by norm_num)
  rw [show (7:ℝ)/4 = 2-1/4 by norm_num, show (9:ℝ)/4 = 2+1/4 by norm_num,
    Real.cos_sub, Real.cos_add]
  nlinarith

theorem component_gaps {S A B : ℝ} (hs : 0 < S) (hb : S/12288 ≤ B) (ha : B ≤ A)
    {p m : ℂ}
    (hp : ‖p - (A:ℂ)*Complex.exp (((9:ℝ)/4:ℝ)*Complex.I)‖ ≤ S/100000000)
    (hm : ‖m - (B:ℂ)*Complex.exp ((-(7:ℝ)/4:ℝ)*Complex.I)‖ ≤ S/100000000) :
    S/200000 < m.re-p.re ∧ S/200000 < p.im-m.im := by
  have hpr := (Complex.abs_re_le_norm _).trans hp
  have hmr := (Complex.abs_re_le_norm _).trans hm
  have hpi := (Complex.abs_im_le_norm _).trans hp
  have hmi := (Complex.abs_im_le_norm _).trans hm
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, neg_div, Real.cos_neg,
    Real.sin_neg, abs_le] at hpr hmr hpi hmi
  have hc : cos (9/4) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
    (by linarith [Real.pi_lt_d2]) (by linarith [Real.pi_gt_three])
  have hb' : 0 < B := by linarith
  have ha' : 0 < A := by linarith
  constructor
  · linarith [mul_lt_mul_of_pos_left cosine_gap hb', mul_le_mul_of_nonpos_right ha hc.le]
  · have ht : 1/2 < sin (7/4) := sine_lower le_rfl (by norm_num)
    have hu : 1/2 < sin (9/4) := sine_lower (by norm_num) le_rfl
    linarith [mul_lt_mul_of_pos_left ht hb', mul_lt_mul_of_pos_left hu ha']

end Theorem11.FirstPair
#print axioms Theorem11.FirstPair.projection
#print axioms Theorem11.FirstPair.paired_lower
#print axioms Theorem11.FirstPair.component_gaps
