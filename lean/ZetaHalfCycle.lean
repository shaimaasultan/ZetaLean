import ZetaCycleSurplus

/-! Half-cycle phase and the distinct-base surplus at wide spacing. -/
noncomputable section
open Filter
namespace Theorem11.Energy.EdgeCorrelation.Wide

def r := Real.exp (-Real.pi / 2)

theorem half_cell (n : ℕ) (x : ℝ) : cell h (n+2) x = cell h n x + Real.pi := by
  unfold cell h
  push_cast
  ring

theorem half_ratio : r^2 = endRatio h := by
  rw [ratio,r,pow_two,← Real.exp_add]
  congr 1
  ring

def half (n : ℕ) := r * distinct h n - distinct h (n+2)

theorem half_join (n : ℕ) : surplus n = r * half n + half (n+2) := by
  unfold half
  rw [show n+2+2=n+4 by omega, wide_step, ← half_ratio]
  ring

theorem four_halves (n : ℕ) :
    paired n = r^3 * half n + r^2 * half (n+2) + r * half (n+4) + half (n+6) := by
  rw [paired,half_join,half_join,← half_ratio]
  ring

theorem paired_endpoint (n : ℕ) :
    paired n = (endRatio h)^2 * distinct h n - distinct h (n+8) := by
  rw [wide_pair,paired]
  ring

def wave (k t : ℝ) := Complex.exp ((k : ℂ) * t * Complex.I)

theorem wave_shift (k t u : ℝ) : wave k (t+u) = wave k t * wave k u := by
  simp only [wave,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]

theorem odd_shift (j : ℤ) (t : ℝ) :
    wave (2*j+1) (t+Real.pi) = -wave (2*j+1) t := by
  have hw : wave (2*j+1) Real.pi = -1 := by
    unfold wave
    push_cast
    rw [show (2*(j:ℂ)+1)*Real.pi*Complex.I =
      (j:ℂ)*(2*Real.pi*Complex.I)+Real.pi*Complex.I by ring, Complex.exp_add,
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I, one_zpow, one_mul]
  rw [wave_shift,hw,mul_neg_one]

theorem odd_return (j : ℤ) (t : ℝ) :
    wave (2*j+1) (t+2*Real.pi) = wave (2*j+1) t := by
  rw [show t+2*Real.pi=t+Real.pi+Real.pi by ring,odd_shift,odd_shift,neg_neg]

/-- z includes both amplitudes and the initial relative phase. -/
def beat (z : ℂ) (k t : ℝ) := 2 * (z * wave k t).re

theorem beat_flip (z : ℂ) (j : ℤ) (n : ℕ) (x : ℝ) :
    beat z (2*j+1) (cell h (n+2) x) = -beat z (2*j+1) (cell h n x) := by
  simp [beat,half_cell,odd_shift]
  ring

theorem beat_weighted (z : ℂ) (j : ℤ) (n : ℕ) (x : ℝ) :
    r * beat z (2*j+1) (cell h n x) + beat z (2*j+1) (cell h (n+2) x) =
      (r-1) * beat z (2*j+1) (cell h n x) := by
  rw [beat_flip]
  ring

def pairSum (c : ℕ → ℝ) (n : ℕ) := c n + c (n+2)
def pairDiff (c : ℕ → ℝ) (n : ℕ) := c n - c (n+2)
def credit (c : ℕ → ℝ) (n : ℕ) := (endRatio h)^2 * c n - c (n+8)

theorem sum_credit (n : ℕ) :
    credit (pairSum (distinct h)) n = paired n + paired (n+2) := by
  simp only [credit,pairSum,paired_endpoint]
  rw [show n+8+2=n+2+8 by omega]
  ring

theorem diff_credit (n : ℕ) :
    credit (pairDiff (distinct h)) n = paired n - paired (n+2) := by
  simp only [credit,pairDiff,paired_endpoint]
  rw [show n+8+2=n+2+8 by omega]
  ring

theorem phase_margin (n : ℕ) (δ : ℝ) :
    |credit (pairDiff (distinct h)) n| + 2*δ ≤ credit (pairSum (distinct h)) n ↔
      δ ≤ paired n ∧ δ ≤ paired (n+2) := by
  rw [sum_credit,diff_credit,← le_sub_iff_add_le,abs_le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem phase_iff : PositivePairs ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    |credit (pairDiff (distinct h)) n| + 2*δ ≤ credit (pairSum (distinct h)) n := by
  constructor
  · rintro ⟨δ,hδ,hp⟩
    exact ⟨δ,hδ,(hp.and ((tendsto_add_atTop_nat 2).eventually hp)).mono
      fun n hn => (phase_margin n δ).mpr hn⟩
  · rintro ⟨δ,hδ,hp⟩
    exact ⟨δ,hδ,hp.mono fun n hn => ((phase_margin n δ).mp hn).1⟩

theorem flip_obstruction {c : ℕ → ℝ} (hf : ∀ n, c (n+2) = -c n) (n : ℕ) :
    ¬ (0 < credit c n ∧ 0 < credit c (n+2)) := by
  have he : credit c (n+2) = -credit c n := by
    unfold credit
    rw [show n+2+8=n+8+2 by omega,hf n,hf (n+8)]
    ring
  rw [he]
  rintro ⟨a,b⟩
  linarith

theorem no_pure_flip (z : ℂ) (j : ℤ) (x : ℝ) (n : ℕ) :
    let c := fun m => beat z (2*j+1) (cell h m x)
    ¬ (0 < credit c n ∧ 0 < credit c (n+2)) :=
  flip_obstruction (fun m => beat_flip z j m x) n

def beatMean (z : ℂ) (k : ℝ) (n : ℕ) :=
  ∫ x in (0:ℝ)..1, beat z k (cell h n x)

theorem mean_flip (z : ℂ) (j : ℤ) (n : ℕ) :
    beatMean z (2*j+1) (n+2) = -beatMean z (2*j+1) n := by
  unfold beatMean
  simp only [beat_flip,intervalIntegral.integral_neg]

theorem mean_obstruction (z : ℂ) (j : ℤ) (n : ℕ) :
    ¬ (0 < credit (beatMean z (2*j+1)) n ∧ 0 < credit (beatMean z (2*j+1)) (n+2)) :=
  flip_obstruction (mean_flip z j) n

lemma shift_two {f : ℕ → ℝ} (hf : UpperSubexp h f) :
    UpperSubexp h (fun n => f (n+2)) := by
  intro ε he
  obtain ⟨B,hB,hb⟩ := hf ε he
  refine ⟨B*Real.exp (ε*h*2),by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 2).eventually hb] with n hn
  change f (n+2) ≤ B * Real.exp (ε*h*↑(n+2 : ℕ)) at hn
  refine hn.trans ?_
  push_cast
  rw [show ε*h*((n:ℝ)+2)=ε*h*2+ε*h*n by ring,Real.exp_add,mul_assoc B]


/-- Energy nonnegativity controls the negative part of the shifted correlation. -/
theorem sum_iff_rh : UpperSubexp h (pairSum (distinct h)) ↔ RiemannHypothesis := by
  rw [← distinct_iff_rh]
  constructor
  · intro hs ε he
    obtain ⟨B,hB,hb⟩ := hs ε he
    obtain ⟨D,hD,hd⟩ := shift_two group_subexp ε he
    refine ⟨B+D,add_nonneg hB hD,?_⟩
    filter_upwards [hb,hd] with n hn hm
    have hp := energy_nonneg h (FullPowers.edge h) (n+2)
    rw [wide_split] at hp
    unfold pairSum at hn
    rw [add_mul]
    linarith only [hn,hp,(le_abs_self _).trans hm]
  · intro hs ε he
    obtain ⟨B,hB,hb⟩ := hs ε he
    obtain ⟨D,hD,hd⟩ := shift_two hs ε he
    refine ⟨B+D,add_nonneg hB hD,?_⟩
    filter_upwards [hb,hd] with n hn hm
    rw [add_mul]
    exact add_le_add hn hm

theorem sum_forces_pairs (hd : Tendsto (increment (diag h)) atTop atTop)
    (hs : UpperSubexp h (pairSum (distinct h))) : PositivePairs :=
  (paired_iff hd).mpr (sum_iff_rh.mp hs)

def growingBeat (a : ℝ) (z : ℂ) (k t : ℝ) := Real.exp (a*t) * beat z k t

theorem weighted_shift (a : ℝ) (z : ℂ) (j : ℤ) (n : ℕ) (x : ℝ) :
    r * growingBeat a z (2*j+1) (cell h n x) +
      growingBeat a z (2*j+1) (cell h (n+2) x) =
    (r - Real.exp (a*Real.pi)) * growingBeat a z (2*j+1) (cell h n x) := by
  unfold growingBeat
  rw [beat_flip,half_cell,mul_add,Real.exp_add]
  ring

theorem weighted_lock (a : ℝ) : r - Real.exp (a*Real.pi) = 0 ↔ a = -1/2 := by
  rw [sub_eq_zero,r,Real.exp_eq_exp]
  constructor
  · intro he
    apply mul_right_cancel₀ Real.pi_ne_zero
    linarith
  · intro he
    rw [he]
    ring

#print axioms half_cell
#print axioms half_ratio
#print axioms half_join
#print axioms four_halves
#print axioms paired_endpoint
#print axioms wave_shift
#print axioms odd_shift
#print axioms odd_return
#print axioms beat_flip
#print axioms beat_weighted
#print axioms sum_credit
#print axioms diff_credit
#print axioms phase_margin
#print axioms phase_iff
#print axioms flip_obstruction
#print axioms no_pure_flip
#print axioms mean_flip
#print axioms mean_obstruction
#print axioms shift_two
#print axioms sum_iff_rh
#print axioms sum_forces_pairs
#print axioms weighted_shift
#print axioms weighted_lock
end Theorem11.Energy.EdgeCorrelation.Wide
