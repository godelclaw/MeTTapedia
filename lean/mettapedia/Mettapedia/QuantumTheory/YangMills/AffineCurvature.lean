import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reconstructing the affine curvature tensor

A plane wave tests a two-form of the shape p ∧ v. In four dimensions
these tests leave one alternating component undetermined. We compute
the projection, bound the visible part using only four signed evaluations
per coefficient and recover the full tensor with additional comparisons
under coordinate transpositions. The alternating term also has a finite
Laurent representative with exactly zero potential symbol.
-/

noncomputable section
set_option autoImplicit false
open Finset

namespace Mettapedia.QuantumTheory.YangMills.AffineCurvature

variable {ι : Type*}

abbrev Tensor (ι : Type*) := ι → ι → ι → ι → ℝ

/-- Symmetry of a quadratic form in oriented faces. -/
structure Pairs (A : Tensor ι) : Prop where
  left : ∀ i j k l, A j i k l = -A i j k l
  right : ∀ i j k l, A i j l k = -A i j k l
  exchange : ∀ i j k l, A k l i j = A i j k l

def Cross (A : Tensor ι) : Prop := ∀ i j k l, A k j i l = -A i j k l

def alt (A : Tensor ι) : Tensor ι :=
  fun i j k l => (A i j k l + A j k i l + A k i j l) / 3

variable {A : Tensor ι}

theorem Pairs.cross (h : Pairs A) : Cross (alt A) := by
  intro i j k l
  unfold alt
  rw [h.left j k, h.left i j, h.left k i]
  ring

theorem Pairs.alt_pairs (h : Pairs A) : Pairs (alt A) := by
  constructor
  · intro i j k l
    unfold alt
    rw [h.left i j, h.left k i, h.left j k]
    ring
  · intro i j k l
    unfold alt
    rw [h.right i j k, h.exchange i k j l, h.exchange j k l i, h.left k i, h.right j k i]
    ring
  · intro i j k l
    unfold alt
    rw [h.exchange i j k l, h.right l i j k, h.left i l j k, h.exchange j k i l,
      h.right i k j l, h.left k i j l]
    ring

theorem Pairs.alt_eq (h : Pairs A) (ha : Cross A) : alt A = A := by
  funext i j k l
  unfold alt
  rw [h.left k j i, ha i j k l, ha j i k l, h.left i j k]
  ring

section Waves

variable [Fintype ι]

/-- Evaluation on p ∧ v, summing over ordered pairs with the skew convention. -/
def wave (A : Tensor ι) (p v : ι → ℝ) : ℝ :=
  ∑ i, p i * ∑ j, v j * ∑ k, p k * ∑ l, v l * A i j k l

private lemma antisum {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (f : ι → ι → 𝕜) (h : ∀ i k, f k i = -f i k) : ∑ i, ∑ k, f i k = 0 := by
  have he : ∑ i, ∑ k, f i k = -(∑ i, ∑ k, f i k) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => h i k
  have hz : (2 : 𝕜) * (∑ i, ∑ k, f i k) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

theorem Cross.wave_eq_zero (h : Cross A) (p v : ι → ℝ) : wave A p v = 0 := by
  unfold wave
  simp only [mul_sum]
  refine Eq.trans ?_ (antisum (fun i j => p i * p j * (∑ k, ∑ l, v k * (v l * A i k j l))) ?_)
  swap
  · intro i j
    rw [mul_comm (p j), ← mul_neg]
    congr 1
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [h i k j l]
    ring
  · simp only [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by ring

variable [DecidableEq ι]

def line (i k : ι) (s : ℝ) : ι → ℝ :=
  fun j => (if i = j then 1 else 0) + (if k = j then s else 0)

lemma line_dot (i k : ι) (s : ℝ) (u : ι → ℝ) :
    ∑ j, line i k s j * u j = u i + s * u k := by
  simp [line, add_mul, ite_mul, sum_add_distrib]

lemma Pairs.polarize (h : Pairs A) (i j k l : ι) :
    wave A (line i k 1) (line j l 1) - wave A (line i k 1) (line j l (-1)) -
    wave A (line i k (-1)) (line j l 1) + wave A (line i k (-1)) (line j l (-1)) =
      8 * (A i j k l + A k j i l) := by
  simp only [wave, line_dot]
  rw [h.exchange i j k l, h.exchange k j i l]
  ring

theorem Pairs.wave_kernel (h : Pairs A) : (∀ p v, wave A p v = 0) ↔ A = alt A := by
  constructor
  · intro hn
    symm
    apply h.alt_eq
    intro i j k l
    have hc := h.polarize i j k l
    simp only [hn] at hc
    linarith
  · intro he p v
    rw [he]
    exact h.cross.wave_eq_zero p v

/-- Only momenta and polarizations with two signed coordinate terms occur. -/
def Samples (A : Tensor ι) (δ : ℝ) : Prop :=
  ∀ i j k l, ∀ s ∈ ({-1, 1} : Finset ℝ), ∀ t ∈ ({-1, 1} : Finset ℝ),
    |wave A (line i k s) (line j l t)| ≤ δ

variable {δ ζ : ℝ}

theorem Pairs.cross_bound (h : Pairs A) (hs : Samples A δ) (i j k l : ι) :
    |A i j k l + A k j i l| ≤ δ / 2 := by
  have hp := h.polarize i j k l
  have hpp := abs_le.mp (hs i j k l 1 (by simp) 1 (by simp))
  have hnp := abs_le.mp (hs i j k l (-1) (by simp) 1 (by simp))
  have hpn := abs_le.mp (hs i j k l 1 (by simp) (-1) (by simp))
  have hnn := abs_le.mp (hs i j k l (-1) (by simp) (-1) (by simp))
  exact abs_le.mpr (by constructor <;> linarith)

/-- The coefficient error after projection is at most one third of the
largest absolute measurement in the finite family. -/
theorem Pairs.projection_bound (h : Pairs A) (hs : Samples A δ) (i j k l : ι) :
    |A i j k l - alt A i j k l| ≤ δ / 3 := by
  have ha := abs_le.mp (h.cross_bound hs i j k l)
  have hb := abs_le.mp (h.cross_bound hs j i k l)
  rw [h.left i j k] at hb
  unfold alt
  rw [h.left k j i]
  exact abs_le.mpr (by constructor <;> linarith)

/-- The other test compares the tensor before and after a transposition of
axes, with the same bound on each ordered component. -/
def Transpositions (A : Tensor ι) (ζ : ℝ) : Prop :=
  ∀ a b i j k l, let σ := Equiv.swap a b
                 |A i j k l - A (σ i) (σ j) (σ k) (σ l)| ≤ ζ

omit [Fintype ι] in
lemma Pairs.orientation (h : Pairs A) (ht : Transpositions A ζ) (i j k l : ι) :
    |alt A i j k l| ≤ ζ / 2 := by
  have hζ := (abs_nonneg _).trans (ht i k i j k l)
  have hz : alt A i j k l = -alt A i j k l → |alt A i j k l| ≤ ζ / 2 :=
    fun he => abs_le.mpr (by constructor <;> linarith)
  by_cases hj : j = i
  · subst j; exact hz (h.alt_pairs.left i i k l)
  by_cases hl : l = k
  · subst l; exact hz (h.alt_pairs.right i j k k)
  by_cases hj' : j = k
  · subst j
    apply hz
    rw [← h.cross i k k l]
    linarith [h.alt_pairs.left k k i l, h.cross i k k l]
  by_cases hl' : l = i
  · subst l
    apply hz
    linarith [h.alt_pairs.right k j i i, h.cross i j k i]
  have hv : ∀ a b c d,
      |alt A a b c d - alt A (Equiv.swap i k a) (Equiv.swap i k b)
        (Equiv.swap i k c) (Equiv.swap i k d)| ≤ ζ := by
    intro a b c d
    unfold alt
    have h₁ := abs_le.mp (ht i k a b c d)
    have h₂ := abs_le.mp (ht i k b c a d)
    have h₃ := abs_le.mp (ht i k c a b d)
    exact abs_le.mpr (by constructor <;> linarith)
  have he := hv i j k l
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj hj',
    Equiv.swap_apply_of_ne_of_ne hl' hl, h.cross i j k l] at he
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp he])

theorem Pairs.recover (h : Pairs A) (hs : Samples A δ) (ht : Transpositions A ζ)
    (i j k l : ι) : |A i j k l| ≤ δ / 3 + ζ / 2 := by
  have he := abs_le.mp (h.projection_bound hs i j k l)
  have ho := abs_le.mp (h.orientation ht i j k l)
  exact abs_le.mpr (by constructor <;> linarith)

end Waves

section Four

variable {B : Tensor (Fin 4)}

/-- In dimension four one additional component suffices. -/
theorem Pairs.four (h : Pairs B) (i j k l : Fin 4) :
    |alt B i j k l| ≤ |alt B 0 1 2 3| := by
  have middle : ∀ a b c d, alt B a c b d = -alt B a b c d := by
    intro a b c d
    unfold alt
    rw [h.left c a b, h.left b c a, h.left a b c]
    ring
  have he : ∀ i j k l : Fin 4, alt B i j k l = -alt B i j k l →
      |alt B i j k l| ≤ |alt B 0 1 2 3| := by
    intro a b c d h₀
    rw [show alt B a b c d = 0 by linarith, abs_zero]
    exact abs_nonneg _
  rcases lt_trichotomy i j with hij | hij | hij
  · rcases lt_trichotomy j k with hjk | hjk | hjk
    · rcases lt_trichotomy k l with hkl | hkl | hkl
      · have : i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3 := by omega
        obtain ⟨rfl, rfl, rfl, rfl⟩ := this
        exact le_rfl
      · subst l; exact he i j k k (h.alt_pairs.right i j k k)
      · rw [h.alt_pairs.right i j l k, abs_neg]
        exact h.four i j l k
    · subst k; exact he i j j l (middle i j j l)
    · rw [middle i k j l, abs_neg]
      exact h.four i k j l
  · subst j; exact he i i k l (h.alt_pairs.left i i k l)
  · rw [h.alt_pairs.left j i k l, abs_neg]
    exact h.four j i k l
termination_by 3 * i.val + 2 * j.val + k.val
decreasing_by all_goals omega

theorem Pairs.recover_four (h : Pairs B) {δ ζ : ℝ} (hs : Samples B δ)
    (ht : |alt B 0 1 2 3| ≤ ζ) (i j k l : Fin 4) : |B i j k l| ≤ δ / 3 + ζ := by
  have he := abs_le.mp (h.projection_bound hs i j k l)
  have ho := abs_le.mp ((h.four i j k l).trans ht)
  exact abs_le.mpr (by constructor <;> linarith)

/-- Polarize the two disjoint coordinate planes and alternate. -/
def face (a b i j : Fin 4) : ℝ :=
  (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0)

def planes : Tensor (Fin 4) := fun i j k l =>
  3 * (face 0 1 i j * face 2 3 k l + face 2 3 i j * face 0 1 k l)

theorem planes_pairs : Pairs planes := by
  have hf (a b i j : Fin 4) : face a b j i = -face a b i j := by
    simp [face, and_comm]
  constructor
  · intro i j k l
    rw [planes, planes, hf 0 1 i j, hf 2 3 i j]
    ring
  · intro i j k l
    rw [planes, planes, hf 0 1 k l, hf 2 3 k l]
    ring
  · intro i j k l
    unfold planes
    ring

theorem invisible :
    Pairs (alt planes) ∧ (∀ p v, wave (alt planes) p v = 0) ∧ alt planes 0 1 2 3 = 1 := by
  refine ⟨planes_pairs.alt_pairs, planes_pairs.cross.wave_eq_zero, ?_⟩
  norm_num [alt, planes, face, Fin.ext_iff]

/-- Every invisible tensor in dimension four is determined by one scalar. -/
theorem Pairs.only_invisible (h : Pairs B) (hn : ∀ p v, wave B p v = 0) :
    B = fun i j k l => B 0 1 2 3 * alt planes i j k l := by
  have hc : Cross B := by rw [h.wave_kernel.mp hn]; exact h.cross
  let D : Tensor (Fin 4) := fun i j k l => B i j k l - B 0 1 2 3 * alt planes i j k l
  have hd : Pairs D := by
    constructor
    · intro i j k l
      unfold D
      rw [h.left i j, invisible.1.left i j]
      ring
    · intro i j k l
      unfold D
      rw [h.right i j k, invisible.1.right i j k]
      ring
    · intro i j k l
      unfold D
      rw [h.exchange i j k l, invisible.1.exchange i j k l]
  have he : Cross D := by
    intro i j k l
    unfold D
    rw [hc i j k l, planes_pairs.cross i j k l]
    ring
  funext i j k l
  have h₀ : D 0 1 2 3 = 0 := by simp [D, invisible.2.2]
  have hb := hd.four i j k l
  rw [hd.alt_eq he, h₀, abs_zero, abs_nonpos_iff] at hb
  exact sub_eq_zero.mp hb

end Four

section Shift

/-- The two variables are the forward and backward phases of each direction. -/
def shift (A : Tensor ι) (z w : ι → ℂ) (i j k l : ι) : ℂ :=
  A i j k l * (z i * z j + w k * w l) / 2

lemma shift_one (i j k l : ι) : shift A 1 1 i j k l = A i j k l := by
  simp only [shift, Pi.one_apply]
  ring

lemma Pairs.adjoint (h : Pairs A) (z w : ι → ℂ) (i j k l : ι) :
    shift A w z k l i j = shift A z w i j k l := by
  rw [shift, shift, h.exchange i j k l, add_comm (w k * w l)]

private lemma phase (z w : ι → ℂ) (hz : ∀ i, w i * z i = 1) (i j k l : ι) :
    (w i - 1) * (z k - 1) * (z i * z j + w k * w l) =
      -(z i - 1) * (z k - 1) * z j - (w i - 1) * (w k - 1) * w l := by
  have hi : (w i - 1) * z i = 1 - z i := by rw [sub_mul, hz, one_mul]
  have hk : (z k - 1) * w k = 1 - w k := by rw [sub_mul, mul_comm (z k), hz, one_mul]
  calc
    _ = ((w i - 1) * z i) * (z k - 1) * z j + (w i - 1) * ((z k - 1) * w k) * w l := by ring
    _ = _ := by rw [hi, hk]; ring

/-- The potential Hessian vanishes at every nonzero phase tuple and at
the identity. The value in the curvature coordinates is preserved at one. -/
theorem Cross.null_symbol [Fintype ι] (h : Cross A) (z w : ι → ℂ)
    (hz : ∀ i, w i * z i = 1) (j l : ι) :
    ∑ i, ∑ k, (w i - 1) * (z k - 1) * shift A z w i j k l = 0 := by
  apply antisum
  intro i k
  have hp : (w k - 1) * (z i - 1) * (z k * z j + w i * w l) =
      (w i - 1) * (z k - 1) * (z i * z j + w k * w l) := by
    rw [phase z w hz, phase z w hz]
    ring
  rw [shift, shift, h i j k l, Complex.ofReal_neg]
  calc
    _ = -(A i j k l : ℂ) * ((w k - 1) * (z i - 1) * (z k * z j + w i * w l)) / 2 := by ring
    _ = _ := by rw [hp]; ring

end Shift

end Mettapedia.QuantumTheory.YangMills.AffineCurvature
