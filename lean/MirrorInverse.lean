import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar and finite identities for the primitive odd Gaussian mirror sum. -/
namespace Theorem11.MirrorInverse
open Finset

def norm (x y : ℤ) : ℤ := x^2+y^2

theorem mirrors (x y : ℤ) (f : ℤ → ℝ) :
    f (norm x (-y)) = f (norm x y) ∧ f (norm (-x) y) = f (norm x y) ∧
    f (norm y x) = f (norm x y) ∧ f (norm (-y) (-x)) = f (norm x y) := by
  simp [norm, add_comm]

/-- Convolution of the unit-normalized primitive representation count
with Moebius at a split or inert odd prime. -/
def localCount (split : Bool) (e : ℕ) : ℤ :=
  if e = 0 then 1 else if split then 2 else 0

theorem local_subtract (split : Bool) (e : ℕ) :
    localCount split (e+1) - localCount split e =
      if e = 0 then (if split then 1 else -1) else 0 := by
  cases e <;> cases split <;> simp [localCount]

theorem sign_gap (r j : ℕ) :
    (-1:ℤ)^(r+j) = (if Even r then 1 else -1) * (-1:ℤ)^j := by
  rw [pow_add]
  rcases Nat.even_or_odd r with he|ho
  · rw [if_pos he, he.neg_one_pow]
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow]

def chi (n : ℕ) : ℤ := if n%4 = 1 then 1 else if n%4 = 3 then -1 else 0

theorem chi_prefix (N : ℕ) :
    ∑ n ∈ range N, chi n = if N%4 = 2 ∨ N%4 = 3 then 1 else 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold chi
    split_ifs <;> omega

theorem square_bound (N : ℕ) (a : ℕ → ℤ) (count : ℕ → ℕ)
    (ha : ∀ d, |a d| ≤ 1) :
    |∑ d ∈ range N, a d * ∑ n ∈ range (count d), chi n| ≤ (N:ℤ) := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ range N, (1:ℤ) := by
      apply sum_le_sum
      intro d _
      rw [chi_prefix]
      split <;> simp [ha]
    _ = N := by simp

theorem separate (w interior : ℝ) (h : ℝ) (he : h = w + 2*interior) :
    |w| ≤ |h| + 2*|interior| := by
  rw [he]
  have ht := abs_sub (w+2*interior) (2*interior)
  simpa [abs_mul] using ht

/- A split prime has old local factor (1+z). The initial segment
of the correcting factor has coefficients 1, -2, 2, -2, ... . -/
def correction (k : ℕ) : ℤ := if k = 0 then 1 else 2*(-1)^k

theorem correct_split (k : ℕ) :
    correction (k+1) + correction k = if k = 0 then -1 else 0 := by
  cases k with
  | zero => norm_num [correction]
  | succ k =>
    simp only [correction, Nat.succ_ne_zero, if_false, pow_succ]
    ring

end Theorem11.MirrorInverse
#print axioms Theorem11.MirrorInverse.correct_split
#print axioms Theorem11.MirrorInverse.mirrors
#print axioms Theorem11.MirrorInverse.local_subtract
#print axioms Theorem11.MirrorInverse.sign_gap
#print axioms Theorem11.MirrorInverse.square_bound
#print axioms Theorem11.MirrorInverse.separate
