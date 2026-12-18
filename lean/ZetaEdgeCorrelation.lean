import ZetaFinal
import GammaCells

/-! Fixed-width signed correlations on a complete prime-power cell. -/
noncomputable section
open Filter Finset MeasureTheory
namespace Theorem11.Energy.EdgeCorrelation

def width : ℝ := 1 / (2 * Real.pi)

theorem gamma_edge_width : gammaWidth (height (Real.pi/2)) = width := by
  rw [gamma_width (by constructor <;> linarith [Real.pi_pos]), width]
  ring

theorem width_pos : 0 < width := by unfold width; positivity

theorem width_small : 3 * width < Real.log 2 := by
  have hl := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at hl
  have hw : width < 1/6 := by
    unfold width
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.pi_gt_three])
  linarith

def term (d : ℝ) (i : ℕ) (t : ℝ) :=
  forward d * primeTerm d i t - primeTerm d i (t+d)

lemma term_support {d t : ℝ} {i : ℕ} (ha : term d i t ≠ 0) :
    IsPrimePow i ∧ t-d < Real.log i ∧ Real.log i < t+2*d := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hp
    exact ha (by simp [term, primeTerm, vm, hp])
  · by_contra! h
    have a : d ≤ |t-Real.log i| := by linarith [le_abs_self (t-Real.log i)]
    have b : d ≤ |t+d-Real.log i| := by
      by_cases hd : d ≤ 0
      · exact hd.trans (abs_nonneg _)
      linarith [le_abs_self (t+d-Real.log i)]
    exact ha (by simp [term, primeTerm, max_eq_left (sub_nonpos.mpr a),
      max_eq_left (sub_nonpos.mpr b)])
  · by_contra! h
    have a : d ≤ |t-Real.log i| := by
      by_cases hd : d ≤ 0
      · exact hd.trans (abs_nonneg _)
      linarith [neg_le_abs (t-Real.log i)]
    have b : d ≤ |t+d-Real.log i| := by linarith [neg_le_abs (t+d-Real.log i)]
    exact ha (by simp [term, primeTerm, max_eq_left (sub_nonpos.mpr a),
      max_eq_left (sub_nonpos.mpr b)])

theorem pair_support {d t : ℝ} {i j : ℕ} (hp : term d i t * term d j t ≠ 0) :
    |Real.log i - Real.log j| < 3*d := by
  obtain ⟨_,a,b⟩ := term_support (left_ne_zero_of_mul hp)
  obtain ⟨_,c,e⟩ := term_support (right_ne_zero_of_mul hp)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem same_prime_disjoint {d : ℝ} (hd : 3*d ≤ Real.log 2)
    {i j : ℕ} (hne : i ≠ j) (he : i.minFac = j.minFac) (t : ℝ) :
    term d i t * term d j t = 0 := by
  by_contra hp
  have hi := (term_support (left_ne_zero_of_mul hp)).1
  have hj := (term_support (right_ne_zero_of_mul hp)).1
  have hlog : Real.log 2 ≤ Real.log j.minFac := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (Nat.minFac_prime hj.ne_one).two_le
  have hg := (pair_support hp).trans_le (hd.trans hlog)
  rw [Higher.log_eq hi, Higher.log_eq hj, he] at hg
  have hn : i.factorization j.minFac ≠ j.factorization j.minFac := by
    intro h
    have hx := hi.minFac_pow_factorization_eq
    rw [he, h, hj.minFac_pow_factorization_eq] at hx
    exact hne hx.symm
  have hpos := Real.log_natCast_nonneg j.minFac
  obtain ⟨hl,hu⟩ := abs_lt.mp hg
  rcases lt_or_gt_of_ne hn with h | h
  · have h' : (i.factorization j.minFac : ℝ) + 1 ≤ j.factorization j.minFac := by
      exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hpos]
  · have h' : (j.factorization j.minFac : ℝ) + 1 ≤ i.factorization j.minFac := by
      exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hpos]

/-- The two outer lobes have opposite signs whenever they overlap at this distance. -/
theorem far_nonpos {d t : ℝ} (hd : 0 < d) {i j : ℕ}
    (hg : Real.log i + 2*d ≤ Real.log j) :
    term d i t * term d j t ≤ 0 := by
  by_cases h : term d i t * term d j t = 0
  · exact h.le
  obtain ⟨_,a,_⟩ := term_support (left_ne_zero_of_mul h)
  obtain ⟨_,_,b⟩ := term_support (right_ne_zero_of_mul h)
  have h1 : primeTerm d i (t+d) = 0 := by
    have z : d - |t+d-Real.log i| ≤ 0 := by linarith [le_abs_self (t+d-Real.log i)]
    simp [primeTerm, max_eq_left z]
  have h2 : primeTerm d j t = 0 := by
    have z : d - |t-Real.log j| ≤ 0 := by linarith [neg_le_abs (t-Real.log j)]
    simp [primeTerm, max_eq_left z]
  rw [term, term, h1, h2, sub_zero, mul_zero, zero_sub]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Real.exp_pos _).le (Higher.primeTerm_nonneg hd _ _))
    (neg_nonpos.mpr (Higher.primeTerm_nonneg hd _ _))

theorem edge_finite {d t : ℝ} (hd : 0 < d) {N : ℕ} (hn : Real.exp (t+2*d) < N) :
    FullPowers.edge d t = ↑(∑ i ∈ range N, term d i t) := by
  have a := (Real.exp_lt_exp.mpr (by linarith : t+d < t+2*d)).trans hn
  have b : Real.exp (t+d+d) < N := by rwa [show t+d+d = t+2*d by ring]
  rw [FullPowers.edge, FullPowers.massAt, FullPowers.massAt, primeSum_finite a,
    primeSum_finite b, ← Complex.ofReal_mul, ← Complex.ofReal_sub, mul_sum, ← sum_sub_distrib]
  rfl

def cellTerm (d h : ℝ) (n : ℕ) (r : ℝ) (p : ℕ) := term d p (cell h n r)
def diagMean (d h : ℝ) (n N : ℕ) :=
  ∫ r in (0:ℝ)..1, diagonal (range N) (cellTerm d h n r)
def crossMean (d h : ℝ) (n N : ℕ) :=
  ∫ r in (0:ℝ)..1, cross (range N) (cellTerm d h n r)

lemma term_cont (d h : ℝ) (n p : ℕ) : Continuous (fun r => cellTerm d h n r p) := by
  unfold cellTerm term primeTerm cell
  fun_prop

theorem edge_energy_raw {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (n : ℕ) {N : ℕ}
    (hn : Real.exp (cell h n 1 + 2*d) < N) :
    energy h (FullPowers.edge d) n = diagMean d h n N + crossMean d h n N := by
  have hc := term_cont d h n
  have hi : Continuous (fun r => diagonal (range N) (cellTerm d h n r)) := by
    unfold diagonal
    exact continuous_finset_sum _ (fun p _ => (hc p).pow 2)
  have hj : Continuous (fun r => cross (range N) (cellTerm d h n r)) := by
    unfold cross
    exact continuous_finset_sum _ (fun p _ => continuous_finset_sum _ (fun q _ => (hc p).mul (hc q)))
  rw [diagMean,crossMean,← intervalIntegral.integral_add (hi.intervalIntegrable _ _)
    (hj.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le zero_le_one] at hr
  have ht : cell h n r ≤ cell h n 1 :=
    mul_le_mul_of_nonneg_left (add_le_add_left hr.2 _) hh.le
  dsimp only
  rw [edge_finite hd ((Real.exp_le_exp.mpr (add_le_add_right ht (2*d))).trans_lt hn),
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact square_pairs (range N) (cellTerm d h n r)

theorem integrated_pairs (d h : ℝ) (n N : ℕ) :
    crossMean d h n N = ∑ p ∈ range N, ∑ q ∈ (range N).erase p,
      ∫ r in (0:ℝ)..1, cellTerm d h n r p * cellTerm d h n r q := by
  have hc := term_cont d h n
  unfold crossMean cross
  rw [intervalIntegral.integral_finset_sum]
  · apply sum_congr rfl
    intro p _
    exact intervalIntegral.integral_finset_sum (fun q _ =>
      ((hc p).mul (hc q)).intervalIntegrable _ _)
  · intro p _
    exact (continuous_finset_sum _ (fun q _ => (hc p).mul (hc q))).intervalIntegrable _ _


/-- Ordered signed correlations on the actual cell, including boundary truncation. -/
def pair (d : ℝ) (n i j : ℕ) :=
  ∫ r in (0:ℝ)..1, cellTerm d d n r i * cellTerm d d n r j

def distinct (d : ℝ) (n : ℕ) :=
  ∑ i ∈ range (cutoff d d n), ∑ j ∈ range (cutoff d d n),
    if i.minFac = j.minFac then 0 else pair d n i j

theorem pair_far {d : ℝ} (hd : 0 < d) (n i j : ℕ)
    (hg : 2*d ≤ |Real.log i - Real.log j|) : pair d n i j ≤ 0 := by
  unfold pair
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro r _
  apply neg_nonneg.mpr
  unfold cellTerm
  rcases le_abs.mp hg with h | h
  · rw [mul_comm]
    exact far_nonpos hd (by linarith)
  · exact far_nonpos hd (by linarith)

theorem edge_energy_split {d : ℝ} (hd : 0 < d) (hs : 3*d ≤ Real.log 2) (n : ℕ) :
    energy d (FullPowers.edge d) n = diagMean d d n (cutoff d d n) + distinct d n := by
  rw [edge_energy_raw hd hd n (cutoff_gt d d n), integrated_pairs, distinct]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← add_sum_erase _ (fun j => if i.minFac = j.minFac then (0:ℝ) else pair d n i j) hi,
    if_pos rfl, zero_add]
  apply sum_congr rfl
  intro j hj
  split
  next he =>
    simp only [cellTerm, same_prime_disjoint hs (mem_erase.mp hj).1.symm he,
      intervalIntegral.integral_zero]
  · rfl

def edgeCap (d : ℝ) := forward d * (1/d) + 1/d

lemma term_square {d t l u : ℝ} (hd : 0 < d) (hl : l ≤ t-2*d)
    (hu : t+2*d ≤ u) (i : ℕ) :
    term d i t ^2 ≤ (u*edgeCap d)^2 / Real.exp l := by
  by_cases h : term d i t = 0
  · rw [h, zero_pow (by decide : 2 ≠ 0)]
    positivity
  obtain ⟨hp,ha,hb⟩ := term_support h
  have hi : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by have := hp.two_le; omega)
  have hlow : Real.exp l ≤ i := by
    rw [← Real.exp_log hi]
    apply Real.exp_le_exp.mpr
    linarith
  have hm : |vm i| ≤ u := by
    rw [vm, if_pos hp, abs_of_nonneg (Real.log_natCast_nonneg _)]
    have hpos : (0:ℝ) < i.minFac := by exact_mod_cast (Nat.minFac_prime hp.ne_one).pos
    exact (Real.log_le_log hpos (by exact_mod_cast Nat.minFac_le (by
      have := hp.two_le; omega : 0 < i))).trans (hb.le.trans hu)
  let K := fun x : ℝ => max 0 (d-|x-Real.log i|)/d^2
  have hf : 0 ≤ forward d := (Real.exp_pos _).le
  have hk : |forward d * K t - K (t+d)| ≤ edgeCap d := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg hf]
    exact add_le_add (mul_le_mul_of_nonneg_left (tent_bound hd _) hf) (tent_bound hd _)
  have he := mul_le_mul hm hk (abs_nonneg _) (le_trans (abs_nonneg _) hm)
  rw [← abs_mul] at he
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  rw [show term d i t = vm i * (forward d * K t - K (t+d)) / Real.sqrt i by
    unfold term primeTerm K; ring, div_pow, Real.sq_sqrt hi.le]
  exact div_le_div₀ (sq_nonneg _) hs (Real.exp_pos _) hlow

theorem diag_bound {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (n : ℕ) :
    diagMean d h n (cutoff d h n) ≤
      2 * Real.exp (h+4*d) * ((cell h n 1 + 2*d)*edgeCap d)^2 := by
  let u := cell h n 1 + 2*d
  let l := h*n-2*d
  let M := (u*edgeCap d)^2 / Real.exp l
  let N := cutoff d h n
  have hN : (N:ℝ) ≤ 2*Real.exp u := by
    have hu : 0 ≤ u := by unfold u cell; positivity
    change ((⌊Real.exp u⌋₊+1:ℕ):ℝ) ≤ _
    push_cast
    linarith [Nat.floor_le (Real.exp_pos u).le,Real.one_le_exp_iff.mpr hu]
  have hi : Continuous (fun r => diagonal (range N) (cellTerm d h n r)) := by
    unfold diagonal
    exact continuous_finset_sum _ (fun p _ => (term_cont d h n p).pow 2)
  refine (intervalIntegral.integral_mono_on zero_le_one (hi.intervalIntegrable _ _)
    (intervalIntegrable_const (c := (N:ℝ)*M)) (fun r hr => ?_)).trans ?_
  · have hl : l ≤ cell h n r - 2*d := by unfold l cell; nlinarith [hr.1]
    have hu : cell h n r + 2*d ≤ u := by unfold u cell; nlinarith [hr.2]
    have he := sum_le_sum (s := range N) (fun p _ => term_square hd hl hu p)
    rw [sum_const,card_range,nsmul_eq_mul] at he
    exact he
  · simp only [intervalIntegral.integral_const,sub_zero,one_smul]
    refine (mul_le_mul_of_nonneg_right hN (by unfold M; positivity : 0 ≤ M)).trans ?_
    have he : u = (h+4*d)+l := by unfold u l cell; ring
    change 2*Real.exp u * ((u*edgeCap d)^2 / Real.exp l) ≤ 2*Real.exp (h+4*d)*(u*edgeCap d)^2
    rw [show Real.exp u = Real.exp (h+4*d)*Real.exp l by rw [← Real.exp_add,← he]]
    exact le_of_eq (by field_simp)

theorem diagonal_subexp {d h : ℝ} (hd : 0 < d) (hh : 0 < h) :
    UpperSubexp h (fun n => diagMean d h n (cutoff d h n)) := by
  intro ε he
  have hp : 0 ≤ edgeCap d := by unfold edgeCap forward; positivity
  obtain ⟨C,hC,hb⟩ := linear_subexp (u := fun n => (cell h n 1 + 2*d)*edgeCap d)
    (A := (h+2*d)*edgeCap d) (B := h*edgeCap d) hh (by positivity) (by positivity)
    (fun n => le_of_eq (by unfold cell; ring)) (ε/2) (half_pos he)
  refine ⟨2 * Real.exp (h+4*d) * C^2, by positivity, ?_⟩
  filter_upwards [hb] with n hn
  refine (diag_bound hd hh n).trans ?_
  have hu := pow_le_pow_left₀ (by unfold cell; positivity : 0 ≤ (cell h n 1 + 2*d)*edgeCap d) hn 2
  rw [mul_pow C, pow_two (Real.exp _), ← Real.exp_add,
    show ε / 2 * h * n + ε / 2 * h * n = ε*h*n by ring] at hu
  rw [mul_assoc (2 * Real.exp (h+4*d))]
  exact mul_le_mul_of_nonneg_left hu (by positivity)


theorem edge_pair_iff_subexp {d : ℝ} (hd : 0 < d) (hs : 3*d ≤ Real.log 2) :
    UpperSubexp d (distinct d) ↔ Subexp d (FullPowers.edge d) := by
  constructor
  · intro he ε hp
    obtain ⟨C,hC,hc⟩ := he ε hp
    obtain ⟨B,hB,hdg⟩ := diagonal_subexp hd hd ε hp
    refine ⟨B+C,add_nonneg hB hC,?_⟩
    filter_upwards [hc,hdg] with n hu hv
    rw [edge_energy_split hd hs n,add_mul]
    exact add_le_add hv hu
  · intro he ε hp
    obtain ⟨C,hC,hEv⟩ := he ε hp
    refine ⟨C,hC,?_⟩
    filter_upwards [hEv] with n hu
    rw [edge_energy_split hd hs n] at hu
    have hg : 0 ≤ diagMean d d n (cutoff d d n) :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)
    exact (le_add_of_nonneg_left hg).trans hu

theorem edge_pair_iff_rh : UpperSubexp width (distinct width) ↔ RiemannHypothesis :=
  (edge_pair_iff_subexp width_pos width_small.le).trans
    (Explicit.edge_subexp_iff_rh width_pos)

theorem rh_of_edge_pair_bound (h : UpperSubexp width (distinct width)) :
    RiemannHypothesis :=
  Final.rh_of_edge width_pos ((edge_pair_iff_subexp width_pos width_small.le).mp h)

theorem pair_zero {d : ℝ} (n i j : ℕ) (hg : 3*d ≤ |Real.log i - Real.log j|) :
    pair d n i j = 0 := by
  have hz (r : ℝ) : cellTerm d d n r i * cellTerm d d n r j = 0 := by
    by_contra h
    exact (pair_support h).not_ge hg
  simp only [pair, hz, intervalIntegral.integral_zero]

/-- The inner band keeps both signs. The outer band is subtracted as a credit. -/
def band (d : ℝ) (n : ℕ) (near : Bool) :=
  ∑ i ∈ range (cutoff d d n), ∑ j ∈ range (cutoff d d n),
    if i.minFac = j.minFac then 0 else
      if |Real.log i - Real.log j| < 2*d then
        (if near then pair d n i j else 0)
      else (if near then 0 else -pair d n i j)

theorem band_split (d : ℝ) (n : ℕ) :
    distinct d n = band d n true - band d n false := by
  unfold distinct band
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i.minFac = j.minFac <;>
    by_cases g : |Real.log i - Real.log j| < 2*d <;> simp [h,g]

theorem outer_credit {d : ℝ} (hd : 0 < d) (n : ℕ) : 0 ≤ band d n false := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  by_cases h : i.minFac = j.minFac
  · simp [h]
  by_cases g : |Real.log i - Real.log j| < 2*d
  · simp [h,g]
  simpa [h,g] using (neg_nonneg.mpr (pair_far hd n i j (le_of_not_gt g)))

theorem band_criterion :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      band width n true ≤ C * Real.exp (ε*width*n) + band width n false) ↔
    RiemannHypothesis := by
  rw [← edge_pair_iff_rh, UpperSubexp]
  simp_rw [band_split, sub_le_iff_le_add]

/-- Absolute control of a bounded-degree set of pairs, even with no sign assumption. -/
def sparseAbs (d : ℝ) (n : ℕ) (edges : ℕ → Finset ℕ) :=
  ∫ r in (0:ℝ)..1, ∑ i ∈ range (cutoff d d n), ∑ j ∈ edges i,
    |cellTerm d d n r i * cellTerm d d n r j|

theorem sparse_bound {d : ℝ} (n K : ℕ) (edges : ℕ → Finset ℕ)
    (hout : ∀ i ∈ range (cutoff d d n), (edges i).card ≤ K)
    (hin : ∀ j ∈ range (cutoff d d n),
      ((range (cutoff d d n)).filter fun i => j ∈ edges i).card ≤ K)
    (hsub : ∀ i ∈ range (cutoff d d n), edges i ⊆ range (cutoff d d n)) :
    sparseAbs d n edges ≤ K * diagMean d d n (cutoff d d n) := by
  have hc := term_cont d d n
  unfold sparseAbs diagMean
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (continuous_finset_sum _ (fun i _ =>
      continuous_finset_sum _ (fun j _ => ((hc i).mul (hc j)).abs))).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_finset_sum _ (fun i _ =>
      (hc i).pow 2))).intervalIntegrable _ _
  · intro r _
    exact sparse_pairs _ _ _ K hout hin hsub

theorem sparse_subexp {d : ℝ} (hd : 0 < d) (K : ℕ) (edges : ℕ → ℕ → Finset ℕ)
    (hout : ∀ n i, i ∈ range (cutoff d d n) → (edges n i).card ≤ K)
    (hin : ∀ n j, j ∈ range (cutoff d d n) →
      ((range (cutoff d d n)).filter fun i => j ∈ edges n i).card ≤ K)
    (hsub : ∀ n i, i ∈ range (cutoff d d n) → edges n i ⊆ range (cutoff d d n)) :
    UpperSubexp d (fun n => sparseAbs d n (edges n)) := by
  intro ε he
  obtain ⟨B,hB,h⟩ := diagonal_subexp hd hd ε he
  refine ⟨K*B, by positivity, ?_⟩
  filter_upwards [h] with n hn
  rw [mul_assoc]
  exact (sparse_bound (d := d) n K (edges n) (hout n) (hin n) (hsub n)).trans
    (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))

theorem sign_suffices (h : ∀ᶠ n : ℕ in atTop, distinct width n ≤ 0) :
    RiemannHypothesis := by
  apply rh_of_edge_pair_bound
  intro ε _
  exact ⟨0, le_rfl, by simpa only [zero_mul] using h⟩

/-- The converse needs only a diagonal tending to +∞. -/
theorem sign_iff_of_diag_growth
    (hg : Tendsto (fun n => diagMean width width n (cutoff width width n)) atTop atTop) :
    (∀ᶠ n : ℕ in atTop, distinct width n ≤ 0) ↔ RiemannHypothesis := by
  refine ⟨sign_suffices, fun rh => ?_⟩
  have D := Explicit.contourData width_pos
  have hs := (rh_iff_energy D.width D.strip D.mult D.mass).mp rh
  have hc := control_add D.tail hs
  rw [sub_add_cancel] at hc
  have hv : Controlled width (FullPowers.edge width) := by
    rw [FullPowers.edge_discrepancy]
    exact v_control hc
  obtain ⟨_,B,_,hb⟩ := hv
  filter_upwards [hg.eventually (eventually_ge_atTop B)] with n hn
  have he := hb n
  rw [edge_energy_split width_pos width_small.le] at he
  change B ≤ diagMean width width n (cutoff width width n) at hn
  linarith

#print axioms gamma_edge_width
#print axioms width_pos
#print axioms width_small
#print axioms term_support
#print axioms pair_support
#print axioms same_prime_disjoint
#print axioms far_nonpos
#print axioms edge_finite
#print axioms term_cont
#print axioms edge_energy_raw
#print axioms integrated_pairs
#print axioms pair_far
#print axioms edge_energy_split
#print axioms term_square
#print axioms diag_bound
#print axioms diagonal_subexp
#print axioms edge_pair_iff_subexp
#print axioms edge_pair_iff_rh
#print axioms rh_of_edge_pair_bound
#print axioms pair_zero
#print axioms band_split
#print axioms outer_credit
#print axioms band_criterion
#print axioms sparse_bound
#print axioms sparse_subexp
#print axioms sign_suffices
#print axioms sign_iff_of_diag_growth
end Theorem11.Energy.EdgeCorrelation
