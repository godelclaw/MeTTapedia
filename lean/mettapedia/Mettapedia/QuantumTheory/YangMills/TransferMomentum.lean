import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Group.AddChar
import Mathlib.Tactic.LinearCombination

/-!
# A zero momentum test for a short thermal cylinder

Positivity of shifted partition functions bounds each momentum sector
by the sector of the trivial character. With a lower bound for energy
in terms of each momentum component, the price of summing over the other
sectors is purely geometric. A second spatial section allows the two
ground energies in the short cylinder comparison to cancel exactly.
-/

set_option autoImplicit false
noncomputable section

open Finset Real

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Momentum

variable {ι : Type*}

section Projection

variable {G : Type*} [AddCommGroup G] [Fintype G] (χ : ι → AddChar G ℂ)
  {w : ι → ℝ} {F : G → ℝ}

/-- Projection on a finite group of spatial translations. -/
theorem projection (hF : ∀ a, HasSum (fun i => (w i : ℂ) * χ i a) (F a : ℂ))
    (ψ : AddChar G ℂ) :
    (Fintype.card G : ℂ) * ↑(∑' i : χ ⁻¹' {ψ}, w i) =
      ∑ a, (F a : ℂ) * ψ (-a) := by
  classical
  have h := hasSum_sum (s := univ) (fun a _ => (hF a).mul_right (ψ (-a)))
  rw [← h.tsum_eq, Complex.ofReal_tsum, ← tsum_mul_left,
    _root_.tsum_subtype (χ ⁻¹' {ψ}) (fun i => (Fintype.card G : ℂ) * w i)]
  refine tsum_congr fun i => ?_
  simp only [mul_assoc, ← AddChar.sub_apply, ← Finset.mul_sum, AddChar.sum_eq_ite]
  simp [Set.indicator_apply, sub_eq_zero, mul_comm, mul_ite]

/-- Every character has at most the heat weight of the trivial one. -/
theorem character_le (hF : ∀ a, HasSum (fun i => (w i : ℂ) * χ i a) (F a : ℂ))
    (hp : ∀ a, 0 ≤ F a) (ψ : AddChar G ℂ) :
    (∑' i : χ ⁻¹' {ψ}, w i) ≤ ∑' i : χ ⁻¹' {0}, w i := by
  have h0 := projection χ hF 0
  simp only [AddChar.zero_apply, mul_one, ← Complex.ofReal_sum] at h0
  have h0' : (Fintype.card G : ℝ) * (∑' i : χ ⁻¹' {0}, w i) = ∑ a, F a := by
    exact_mod_cast h0
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G from by positivity)
  rw [h0']
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_mul, Complex.ofReal_natCast,
    projection χ hF ψ]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, AddChar.norm_apply, Complex.norm_of_nonneg (hp _), mul_one, le_refl]

end Projection

abbrev Label := ℤ × ℤ × ℤ

/-- At fixed spatial periods, the heat trace at one integer momentum. -/
def heat (E : ι → ℝ) (p : ι → Label) (t : ℝ) (n : Label) : ℝ :=
  ∑' i : p ⁻¹' {n}, exp (-t * E i)

/-- A time increment can be spent on a momentum bound uniformly in degeneracy. -/
theorem heat_increment {E : ι → ℝ} {p : ι → Label} {t d a : ℝ} {n : Label}
    (ht : Summable (fun i => exp (-t * E i)))
    (ha : ∀ i, p i = n → a ≤ d * E i) :
    heat E p (t+d) n ≤ heat E p t n * exp (-a) := by
  let f (i : p ⁻¹' {n}) := exp (-t * E i)
  have hs : Summable f := ht.subtype _
  unfold heat
  rw [← tsum_mul_right]
  have hb (i : p ⁻¹' {n}) : exp (-(t+d) * E i) ≤ f i * exp (-a) := by
    unfold f
    rw [← exp_add, exp_le_exp]
    linarith only [ha i i.property]
  exact ((hs.mul_right _).of_nonneg_of_le (fun _ => (exp_pos _).le) hb).tsum_le_tsum
    hb (hs.mul_right _)

private def interval (a : ℕ) := Finset.Icc (-(a:ℤ)) a

private theorem card_interval (a : ℕ) : #(interval a) = 2*a+1 := by
  unfold interval
  rw [Int.card_Icc]
  omega

private def box (a b c : ℕ) : Finset Label := interval a ×ˢ interval b ×ˢ interval c

private theorem mem_box {n : Label} {a b c : ℕ} :
    n ∈ box a b c ↔ n.1.natAbs ≤ a ∧ n.2.1.natAbs ≤ b ∧ n.2.2.natAbs ≤ c := by
  simp only [box, interval, mem_product, Finset.mem_Icc]
  omega

private theorem card_box (a b c : ℕ) : #(box a b c) = (2*a+1)*((2*b+1)*(2*c+1)) := by
  simp only [box, card_product, card_interval]

/-- Shell number for spatial periods (1/2,1,1). -/
def short (n : Label) := max (2*n.1.natAbs) (max n.2.1.natAbs n.2.2.natAbs)

/-- Shell number for spatial periods (1,1,L). -/
def long (L : ℕ) (n : Label) := max n.1.natAbs (max n.2.1.natAbs (n.2.2.natAbs/L))

private theorem short_shell {s : Finset Label} {j : ℕ}
    (h : ∀ n ∈ s, short n = j) :
    #s ≤ if j = 0 then 1 else if j = 1 then 8 else (2*j+1)^3 := by
  have hs : s ⊆ box (j/2) j j := by
    intro n hn
    rw [mem_box]
    have := h n hn
    unfold short at this
    omega
  split_ifs with h0 h1
  · subst j
    exact (card_le_card hs).trans (by rw [card_box])
  · subst j
    have hs' : s ⊆ (box (1/2) 1 1).erase 0 := by
      intro n hn
      refine mem_erase.mpr ⟨?_, hs hn⟩
      rintro rfl
      exact absurd (h _ hn) (by decide)
    exact (card_le_card hs').trans (by
      rw [card_erase_of_mem (by rw [mem_box]; decide), card_box])
  · refine (card_le_card hs).trans ?_
    rw [card_box]
    calc
      _ ≤ (2*j+1)*((2*j+1)*(2*j+1)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

private theorem long_shell (L : ℕ) (hL : 0 < L) {s : Finset Label} {j : ℕ}
    (h : ∀ n ∈ s, long L n = j) :
    #s ≤ 2*L*(2*j+1)^3 := by
  have hs : s ⊆ box j j ((j+1)*L-1) := by
    intro n hn
    rw [mem_box]
    have hj := h n hn
    unfold long at hj
    have hl := (Nat.div_lt_iff_lt_mul hL).mp
      (show n.2.2.natAbs / L < j+1 from by omega)
    omega
  refine (card_le_card hs).trans ?_
  rw [card_box]
  have h1 : 2*((j+1)*L-1)+1 ≤ 2*L*(2*j+1) := by
    have : 0 < (j+1)*L := by positivity
    have h2 : 2*((j+1)*L-1)+1 ≤ 2*((j+1)*L) := by omega
    exact h2.trans (by nlinarith)
  calc
    _ ≤ (2*j+1)*((2*j+1)*(2*L*(2*j+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    _ = _ := by ring

private theorem shells {f : Label → ℝ} {a M z c d D r : ℝ} (p : Label → ℕ)
    (hf : HasSum f a) (hm : 0 ≤ M) (hz : 0 ≤ z)
    (hu : ∀ n, f n ≤ M * z ^ p n)
    (hc : ∀ (j : ℕ) (s : Finset Label), (∀ n ∈ s, p n = j) →
      (#s : ℝ) ≤ if j = 0 then c else if j = 1 then d else D*(2*j+1)^3)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (hr1 : r < 1) (hrz : (7/5)^3 * z ≤ r) :
    a ≤ M * (c + d*z + D*125*z^2*(1-r)⁻¹) := by
  let g (j : ℕ) := ∑' i : p ⁻¹' {j}, f i
  have ha : HasSum g a := hf.tsum_fiberwise p
  have hg (j : ℕ) :
      g j ≤ (if j = 0 then c else if j = 1 then d else D*(2*j+1)^3) * (M*z^j) := by
    apply hasSum_le_of_sum_le (hf.summable.subtype (fun i => p i ∈ ({j} : Set ℕ))).hasSum
    intro s
    have hc' := hc j (s.image Subtype.val) (by
      intro i hi
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
      exact x.property)
    rw [card_image_of_injective _ Subtype.val_injective] at hc'
    refine le_trans (sum_le_card_nsmul _ _ (M*z^j) ?_) ?_
    · intro i _
      have hp : p i = j := i.property
      simpa only [Function.comp_apply, hp] using hu i
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc' (by positivity)
  have tail (k : ℕ) :
      (2*((k:ℝ)+2)+1)^3 * z^(k+2) ≤ 125*z^2*r^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h : 2*((k:ℝ)+1+2)+1 ≤ (7/5)*(2*((k:ℝ)+2)+1) := by
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [Nat.cast_succ, Nat.succ_add, pow_succ z, pow_succ r]
      calc
        _ ≤ ((7/5)*(2*((k:ℝ)+2)+1))^3 * (z^(k+2)*z) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (by positivity)
        _ = ((2*((k:ℝ)+2)+1)^3*z^(k+2)) * ((7/5)^3*z) := by ring
        _ ≤ _ := mul_le_mul ih hrz (by positivity) (by positivity)
        _ = _ := by ring
  have h' (k : ℕ) : g (k+2) ≤ M * D * (125*z^2) * r^k := by
    have h := hg (k+2)
    simp only [Nat.add_eq_zero_iff, Nat.reduceEqDiff, and_false,
      Nat.cast_add, Nat.cast_ofNat, ite_false] at h
    convert! h.trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_left (tail k) (mul_nonneg hm hD))) using 1
    ring
  have hsum := hasSum_le h' ((hasSum_nat_add_iff' 2).mpr ha)
    ((hasSum_geometric_of_lt_one hr hr1).mul_left (M * D * (125*z^2)))
  rw [sum_range_succ, sum_range_succ, sum_range_zero] at hsum
  have h0 := hg 0
  have h1 := hg 1
  norm_num at h0 h1
  linarith only [hsum,h0,h1]

private theorem short_exp : exp (-(15*π/8)) ≤ 1/350 := by
  rw [exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by norm_num)]
  have he : (2.71:ℝ)^6 ≤ exp 6 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
      (by linarith [exp_one_gt_d9] : (2.71:ℝ) ≤ exp 1) 6 |>.trans_eq
        (exp_nat_mul 1 6).symm
  have hh : (0.887:ℝ) ≤ exp (15*π/8-6) :=
    le_trans (by linarith [pi_gt_d2]) (add_one_le_exp _)
  have := mul_le_mul he hh (by norm_num) (exp_pos _).le
  rw [← exp_add, add_sub_cancel] at this
  linarith

private theorem long_exp : exp (-(π/2)) ≤ 1/4 := by
  rw [exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by norm_num)]
  have he : (2.71:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hh : (1.57:ℝ) ≤ exp (π/2-1) :=
    le_trans (by linarith [pi_gt_d2]) (add_one_le_exp _)
  have := mul_le_mul he hh (by norm_num) (exp_pos _).le
  rw [← exp_add, add_sub_cancel] at this
  linarith

variable {E : ι → ℝ} {p : ι → Label} {A M : ℝ}

private theorem bound {t d c z : ℝ} {j : Label → ℕ}
    (ht : Summable (fun i => exp (-t * E i))) (hh : ∀ n, heat E p t n ≤ M)
    (hcone : ∀ i, (j (p i) : ℝ) * c ≤ d * E i) (hz : exp (-c) ≤ z)
    (n : Label) : heat E p (t+d) n ≤ M * z ^ j n := by
  have hu := heat_increment (p := p) (a := (j n:ℝ)*c) (d := d) (n := n) ht
    (by intro i hi; simpa only [hi] using hcone i)
  rw [← mul_neg, exp_nat_mul] at hu
  refine hu.trans (mul_le_mul (hh _) (pow_le_pow_left₀ (exp_pos _).le hz _)
    (by positivity) ?_)
  exact le_trans (tsum_nonneg (fun _ => (exp_pos _).le)) (hh n)

/-- Log heat cost of the short spatial period, with energies in units
of the inverse side. The projection is bounded at time 1/16. -/
theorem short_trace (ha : 0 < A) (hm : 0 < M)
    (ht : Summable (fun i => exp (-(1/16) * E i)))
    (hs : HasSum (fun i => exp (-1 * E i)) A)
    (hh : ∀ n, heat E p (1/16) n ≤ M)
    (hcone : ∀ i, 2 * π * short (p i) ≤ E i) :
    log A ≤ log M + 24/1000 := by
  have hu := bound (j := short) (d := 15/16) ht hh
    (fun i => by linarith only [hcone i]) short_exp
  rw [show (1:ℝ)/16+15/16 = 1 from by norm_num] at hu
  have hs' : HasSum (heat E p 1) A := hs.tsum_fiberwise p
  have h := shells (c := 1) (d := 8) (D := 1) (r := 1/20) short
      hs' hm.le (by norm_num) hu (by
        intro j s hj
        rw [one_mul]
        exact_mod_cast short_shell hj)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have : A / M ≤ 1 + 24/1000 := by
    rw [div_le_iff₀ hm]
    linarith only [h,hm]
  have hl := log_le_sub_one_of_pos (div_pos ha hm)
  rw [log_div ha.ne' hm.ne'] at hl
  linarith only [hl,this]


/-- For spatial periods (1,1,L) the geometric price inside the logarithm
is linear in L. -/
theorem long_trace (L : ℕ) (hL : 0 < L) (ha : 0 < A) (hm : 0 < M)
    (ht : Summable (fun i => exp (-(1/4) * E i)))
    (hs : HasSum (fun i => exp (-(1/2) * E i)) A)
    (hh : ∀ n, heat E p (1/4) n ≤ M)
    (hcone : ∀ i, 2 * π * long L (p i) ≤ E i) :
    log A ≤ log M + log (78*L) := by
  have hu := bound (j := long L) (d := 1/4) ht hh
    (fun i => by linarith only [hcone i]) long_exp
  rw [show (1:ℝ)/4+1/4 = 1/2 from by norm_num] at hu
  have hs' : HasSum (heat E p (1/2)) A := hs.tsum_fiberwise p
  have h := shells (c := 2*L) (d := 2*L*27) (D := 2*L) (r := 3/4) (long L)
      hs' hm.le (by norm_num) hu (by
        intro j s hj
        have hc : (#s:ℝ) ≤ 2*L*(2*(j:ℝ)+1)^3 := by exact_mod_cast long_shell L hL hj
        split_ifs with h0 h1
        · subst j
          norm_num at hc
          exact hc
        · subst j
          norm_num at hc
          exact hc
        · exact hc)
      (by positivity) (by norm_num) (by norm_num) (by norm_num)
  rw [← log_mul hm.ne' (by positivity)]
  exact log_le_log ha (by linarith only [h])

/-- Recut one of the three spatial directions at length L. The four
inputs are partition logarithms. A is the relative heat trace at time
one on the section (1/2,1,1), B at half time on (1,1,L). -/
theorem recut {L x y xL yL B : ℝ} (hL : 0 < L)
    (hA : L*x - xL ≤ L*log A) (hy : yL ≤ L*y) (hB : 2*xL - yL ≤ 2*log B) :
    2*x - y ≤ 2*log A + 2*log B / L := by
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hL]
  linarith only [hA,hy,hB]

private lemma cost : log (78 * (8192:ℝ)) ≤ 15 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have he : (2.7:ℝ)^15 ≤ exp 15 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 15 |>.trans_eq
        (exp_nat_mul 1 15).symm
  exact le_trans (by norm_num) he


/-- Energies are relative to the ground. The physical logarithm retains
the common pressure convention through the ground energy offset. -/
structure Section (ι : Type*) where
  energy : ι → ℝ
  offset : ℝ
  nonneg : ∀ i, 0 ≤ energy i
  ground : ι
  zero : energy ground = 0
  finite : ∀ t : ℝ, 0 < t → Summable (fun i => exp (-t*energy i))

namespace Section

variable (X : Section ι)

/-- Heat sum on a subset of the states. -/
def read (s : Set ι) (t : ℝ) : ℝ := ∑' i : s, exp (-t*X.energy i)

/-- Full trace relative to the ground. -/
def total (t : ℝ) : ℝ := ∑' i, exp (-t*X.energy i)

/-- Full log partition function. -/
def partition (t : ℝ) : ℝ := log (X.total t) - t * X.offset

/-- The measured logarithmic defect in a fixed sector. -/
def defect (s : Set ι) (t : ℝ) : ℝ := 2*log (X.read s t) - log (X.read s (2*t))

variable {s : Set ι} {t u : ℝ}

theorem read_one (h : X.ground ∈ s) (ht : 0 < t) : 1 ≤ X.read s t := by
  have he := ((X.finite t ht).subtype (fun i => i ∈ s)).le_tsum ⟨_,h⟩ (fun _ _ => (exp_pos _).le)
  simpa [Function.comp_def, X.zero, read] using! he

theorem total_one (ht : 0 < t) : 1 ≤ X.total t := by
  simpa [X.zero, total] using (X.finite t ht).le_tsum X.ground (fun _ _ => (exp_pos _).le)

theorem total_pos (ht : 0 < t) : 0 < X.total t :=
  lt_of_lt_of_le zero_lt_one (X.total_one ht)

theorem total_anti (ht : 0 < t) (h : t ≤ u) : X.total u ≤ X.total t := by
  refine (X.finite u (ht.trans_le h)).tsum_le_tsum (fun i => exp_le_exp.mpr ?_)
    (X.finite t ht)
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (X.nonneg i)

theorem log_read (h : X.ground ∈ s) (ht : 0 < t) :
    log (X.read s t) ≤ X.defect s t := by
  have h2 : 0 < 2*t := by positivity
  have hu : X.read s (2*t) ≤ X.read s t := by
    refine ((X.finite _ h2).subtype (fun i => i ∈ s)).tsum_le_tsum (fun i => exp_le_exp.mpr ?_)
      ((X.finite _ ht).subtype (fun i => i ∈ s))
    exact mul_le_mul_of_nonneg_right (by linarith) (X.nonneg i)
  unfold defect
  linarith only [log_le_log (zero_lt_one.trans_le (X.read_one h h2)) hu]

theorem read_mono {r : Set ι} (h : s ⊆ r) (ht : 0 < t) :
    X.read s t ≤ X.read r t := by
  classical
  unfold read
  rw [_root_.tsum_subtype s (fun i => exp (-t*X.energy i)),
    _root_.tsum_subtype r (fun i => exp (-t*X.energy i))]
  refine ((X.finite t ht).indicator s).tsum_le_tsum (fun i => ?_) ((X.finite t ht).indicator r)
  simp only [Set.indicator_apply]
  split_ifs with hi hj hj
  · exact le_rfl
  · exact False.elim (hj (h hi))
  · exact (exp_pos _).le
  · exact le_rfl

/-- Positivity of the translated traces gives the needed bound at
a single time, even when projection only uses a finite grid. -/
theorem finite_grid {G : Type*} [AddCommGroup G] [Fintype G]
    (p : ι → Label) (ψ : Label → AddChar G ℂ) {F : G → ℝ} (ht : 0 < t)
    (hF : ∀ a, HasSum (fun i => (exp (-t*X.energy i) : ℂ) * ψ (p i) a) (F a : ℂ))
    (h : ∀ a, 0 ≤ F a) (n : Label) :
    heat X.energy p t n ≤ X.read ((ψ ∘ p) ⁻¹' {0}) t := by
  refine le_trans (X.read_mono (s := p ⁻¹' {n}) ?_ ht)
    (character_le (ψ ∘ p) hF h (ψ n))
  intro i hi
  change p i = n at hi
  exact congrArg ψ hi

end Section


variable {κ ν : Type*}

/-- Read the two short-cylinder volumes along a second direction.
Only the two displayed equalities of rectangular partition functions
are needed for the change of cut. -/
theorem recut_sections (X : Section ι) (Y : Section κ) (C : Section ν)
    {L : ℝ} (hL : 1 ≤ L)
    (hx : X.partition L = Y.partition (1/2)) (hc : C.partition L = Y.partition 1) :
    2*X.partition 1 - C.partition 1 ≤
      2*log (X.total 1) + 2*log (Y.total (1/2)) / L := by
  have hp := zero_lt_one.trans_le hL
  refine recut (xL := X.partition L) (yL := C.partition L) hp ?_ ?_ ?_
  · unfold Section.partition
    linarith only [log_nonneg (X.total_one hp)]
  · have hh := log_le_log (C.total_pos hp) (C.total_anti zero_lt_one hL)
    have h := le_mul_of_one_le_left (log_nonneg (C.total_one zero_lt_one)) hL
    unfold Section.partition
    linarith only [hh,h]
  · rw [hx,hc]
    unfold Section.partition
    linarith only [log_nonneg (Y.total_one zero_lt_one)]

/-- A sufficient pair of projected tests for the six-percent cylinder
criterion. The spatial sections X, Y, C have periods (1/2,1,1),
(1,1,8192), (1,1,1) in units of one common length. The two momentum
bounds are separate hypotheses on the relative energies. -/
theorem two_tests (X : Section ι) (Y : Section κ) (C : Section ν)
    {p : ι → Label} {q : κ → Label} {s : Set ι} {r : Set κ}
    (hx : X.partition 8192 = Y.partition (1/2))
    (hc : C.partition 8192 = Y.partition 1)
    (hX : ∀ i, 2 * π * short (p i) ≤ X.energy i)
    (hY : ∀ i, 2 * π * long 8192 (q i) ≤ Y.energy i)
    (hs : X.ground ∈ s) (hr : Y.ground ∈ r)
    (hp : ∀ n, heat X.energy p (1/16) n ≤ X.read s (1/16))
    (hq : ∀ n, heat Y.energy q (1/4) n ≤ Y.read r (1/4))
    (hx0 : X.defect s (1/16) ≤ 1/500) (hy0 : Y.defect r (1/4) ≤ 8) :
    exp (2*X.partition 1 - C.partition 1) - 1 ≤ 3/50 := by
  have ht : 0 < (1:ℝ)/16 := by norm_num
  have hu : 0 < (1:ℝ)/4 := by norm_num
  have hv : 0 < (1:ℝ)/2 := by norm_num
  have ha := short_trace (X.total_pos zero_lt_one) (zero_lt_one.trans_le (X.read_one hs ht))
    (X.finite _ ht) (X.finite _ zero_lt_one).hasSum hp hX
  have hb := long_trace 8192 (by decide) (Y.total_pos hv)
    (zero_lt_one.trans_le (Y.read_one hr hu)) (Y.finite _ hu) (Y.finite _ hv).hasSum hq hY
  simp only [Nat.cast_ofNat] at hb
  rw [sub_le_iff_le_add, add_comm, ← le_log_iff_exp_le (by norm_num)]
  refine (recut_sections X Y C (by norm_num : (1:ℝ) ≤ 8192) hx hc).trans ?_
  have h1 := ha.trans (add_le_add_left ((X.log_read hs ht).trans hx0) _)
  have h2 := hb.trans (add_le_add ((Y.log_read hr hu).trans hy0) cost)
  refine le_trans ?_ (lt_log_one_add_of_pos (by norm_num : (0:ℝ) < 3/50)).le
  linarith only [h1,h2]

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Momentum
