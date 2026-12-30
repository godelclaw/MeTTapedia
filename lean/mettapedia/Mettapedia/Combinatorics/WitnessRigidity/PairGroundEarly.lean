import Mettapedia.Combinatorics.WitnessRigidity.PairGroundDraw

/-!
# Marked and ordered subsets under the draw distribution
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F F₀ : ((I → ℕ) → ℝ) → ℝ} {f g : (I → ℕ) → ℝ}
variable {K : I → ((I → ℕ) → ℝ) → ℝ} {q w : I → ℕ}

def bit (p : Prop) : ℝ := if p then 1 else 0

def Early (n : ℕ) (A : Finset I) (w : I → ℕ) := ∀ i ∈ A, w i < n

def Sorted (q w : I → ℕ) (A : Finset I) :=
  ∀ i ∈ A, ∀ j ∈ A, q i < q j → w i < w j

def seen (n : ℕ) (A : Finset I) (w : I → ℕ) := bit (Early n A w)

def inOrder (n : ℕ) (A : Finset I) (q w : I → ℕ) :=
  bit (Early n A w ∧ Sorted q w A)

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> simp

theorem bit_mono {p r : Prop} (hp : p → r) : bit p ≤ bit r := by
  by_cases h : p
  · simp [bit,h,hp h]
  simpa [bit,h] using bit_nonneg r

theorem nonneg (h : Average F) (hp : ∀ w, 0 ≤ f w) : 0 ≤ F f :=
  (h.const 0).symm.trans_le (h.mono _ _ hp)

theorem early_first (hi : i ∈ S) :
    Early S.card A (first i w) ↔ Early (S.erase i).card (A.erase i) w := by
  have hh := card_pos.mpr (show S.Nonempty from ⟨_,hi⟩)
  rw [card_erase_of_mem hi]
  constructor
  · intro h j hj
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    have := h j hj
    simp [first,hn] at this
    omega
  intro h j hj
  by_cases hj' : j = i
  · simpa [hj',first] using hh
  have := h j (mem_erase.mpr ⟨hj',hj⟩)
  simp [first,hj']
  omega

theorem sorted_first (h : ∀ j ∈ A, i ∈ A → q i ≤ q j)
    (hs : Sorted q w (A.erase i)) : Sorted q (first i w) A := by
  intro x hx y hy hlt
  have hn : y ≠ i := by rintro rfl; exact (h x hx hy).not_gt hlt
  by_cases he : x = i
  · simp [he,first,hn]
  simpa only [first,ite_eq_right he,ite_eq_right hn,Nat.succ_lt_succ_iff] using
    hs x (mem_erase.mpr ⟨he,hx⟩) y (mem_erase.mpr ⟨hn,hy⟩) hlt

theorem no_early (ha : A.Nonempty) (w : I → ℕ) :
    ¬ Early n A (fun i => n + w i) := by
  obtain ⟨i,hi⟩ := ha
  exact fun h => (Nat.le_add_right _ _).not_gt (h i hi)

def oneOrder (a M : ℕ) := weight a M / a.factorial

structure Sample (S : Finset I) (M : ℕ) (F : ((I → ℕ) → ℝ) → ℝ) : Prop
    extends Uniform S F where
  marked : ∀ A ⊆ S, F (seen S.card A) = weight A.card M
  sorted : ∀ A ⊆ S, ∀ q, oneOrder A.card M ≤ F (inOrder S.card A q)

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
