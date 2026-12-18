import ZetaLean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! A midpoint normalization from the reflected cotangents. The logarithmic
    derivative rule and the choice of angular scale are explicit model choices. -/
noncomputable section
open Real
namespace Theorem11.CotPhase

def cot (u : ℂ) := Complex.cos u / Complex.sin u

theorem pair_identities (u v : ℂ) (hu : Complex.sin u ≠ 0) (hv : Complex.sin v ≠ 0) :
    (cot v - cot u) * (Complex.sin u * Complex.sin v) = Complex.sin (u-v) ∧
    (cot v + cot u) * (Complex.sin u * Complex.sin v) = Complex.sin (u+v) := by
  unfold cot
  rw [Complex.sin_sub, Complex.sin_add]
  constructor <;> field_simp

theorem odd_signal (u v : ℂ) (hu : Complex.sin u ≠ 0) (hv : Complex.sin v ≠ 0)
    (hs : Complex.sin (u+v) ≠ 0) :
    Complex.sin (u+v) * ((cot v - cot u) / (cot v + cot u)) = Complex.sin (u-v) := by
  obtain ⟨hm,hp⟩ := pair_identities u v hu hv
  have hn := left_ne_zero_of_mul (hp.symm ▸ hs : (cot v+cot u)*(Complex.sin u*Complex.sin v) ≠ 0)
  rw [← hp, ← hm]
  field_simp

def W (b : ℝ) (s : ℂ) := -(1/2) * Complex.exp (1 - Complex.cos (b*(s-1/2)))
def H (b : ℝ) (s : ℂ) := b * Complex.sin (b*(s-1/2)) * W b s

theorem derivative (b : ℝ) (s : ℂ) : HasDerivAt (W b) (H b s) s := by
  have h := (((((hasDerivAt_id' s).sub_const (1/2)).const_mul (b:ℂ)).ccos).const_sub
    (1:ℂ)).cexp.const_mul (-(1/2):ℂ)
  convert h using 1
  unfold H W
  ring

theorem cotangent_rule (b : ℝ) (s u v : ℂ) (he : u-v = b*(s-1/2))
    (hu : Complex.sin u ≠ 0) (hv : Complex.sin v ≠ 0) (hs : Complex.sin (u+v) ≠ 0) :
    deriv (W b) s / W b s =
      b * (Complex.sin (u+v) * ((cot v - cot u) / (cot v + cot u))) := by
  have hn : W b s ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  rw [(derivative b s).deriv, H, mul_div_cancel_right₀ _ hn, odd_signal u v hu hv hs, he]

theorem reflected (b : ℝ) (s : ℂ) :
    W b (1-s) = W b s ∧ H b (1-s) = -H b s := by
  have he : (b:ℂ)*(1-s-1/2) = -(b*(s-1/2)) := by ring
  have hw : W b (1-s) = W b s := by unfold W; rw [he, Complex.cos_neg]
  refine ⟨hw, ?_⟩
  unfold H
  rw [he, Complex.sin_neg, hw]; ring

theorem node_lock (b : ℝ) (s : ℂ) (n : ℤ) (he : (b:ℂ)*(s-1/2) = n*(2*π)) :
    W b s = -1/2 ∧ H b s = 0 := by
  have hs := Complex.sin_add_int_mul_two_pi 0 n
  rw [zero_add,Complex.sin_zero] at hs
  unfold H W
  rw [he, Complex.cos_int_mul_two_pi, hs, sub_self, Complex.exp_zero]
  norm_num

theorem fixed_grid (a : ℝ) (ha : 0 < a) (n : ℤ) :
    W (4*π*a) (((n:ℂ)+a)/(2*a)) = -1/2 ∧ H (4*π*a) (((n:ℂ)+a)/(2*a)) = 0 := by
  apply node_lock _ _ n
  have hn : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  push_cast
  field_simp
  ring

theorem nonreal (b : ℝ) (hb : 0 < b) (w : ℂ) (hw : w.im ≠ 0) : H b w ≠ 0 := by
  have hn : Complex.sin (b*(w-1/2)) ≠ 0 := by
    intro hz
    obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp hz
    have he := congrArg Complex.im hk
    norm_num [Complex.mul_im] at he
    exact hw (he.resolve_left hb.ne')
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') hn)
    (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))

theorem mode (b : ℝ) (hb : 0 < b) (w : ℂ) (hw : w.im ≠ 0)
    (hz : entireXi w = 0) (x : ℂ) :
    ∃ m : ℕ, 0 < m ∧
      ResidueLimit (fun s => xiSlope s * H b s * Complex.exp (Complex.I*s*x)) w
        (m * H b w * Complex.exp (Complex.I*w*x)) ∧
      (m : ℂ) * H b w * Complex.exp (Complex.I*w*x) ≠ 0 := by
  obtain ⟨m,hm,hl⟩ := xi_order_residue hz
  have hc : ContinuousAt (H b) w := by unfold H W; fun_prop
  have he : ContinuousAt (fun s => Complex.exp (Complex.I*s*x)) w := by fun_prop
  exact ⟨m,hm,(hl.times hc).times he,mul_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (nonreal b hb w hw)) (Complex.exp_ne_zero _)⟩

end Theorem11.CotPhase
#print axioms Theorem11.CotPhase.odd_signal
#print axioms Theorem11.CotPhase.cotangent_rule
#print axioms Theorem11.CotPhase.derivative
#print axioms Theorem11.CotPhase.reflected
#print axioms Theorem11.CotPhase.fixed_grid
#print axioms Theorem11.CotPhase.mode
