import Mathlib.Combinatorics.KatonaCircle
import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesArc

/-!
# Intersecting antichains of short circular intervals
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

namespace Circle

variable [Fintype J] {Z : I → Finset J}


structure Short (Z : I → Finset J) : Prop where
  half : ∀ i, 2 * (Z i).card ≤ Fintype.card J
  meets : ∀ i j, ∃ y, y ∈ Z i ∧ y ∈ Z j
  anti : ∀ i j, Z i ⊆ Z j → i = j

theorem Short.pos (h : Short Z) (i : I) : 0 < (Z i).card := by
  obtain ⟨y,hy,_⟩ := h.meets i i
  exact card_pos.mpr ⟨y,hy⟩

variable [NeZero (Fintype.card J)] {σ : Numbering J}
variable {p q r : I × Fin (Fintype.card J)}

def shift (z : Fin (Fintype.card J)) (σ : Numbering J) : Numbering J :=
  σ.trans (Equiv.subRight z)

def Occurs (σ : Numbering J) (Z : I → Finset J) (p : I × Fin (Fintype.card J)) :=
  Numbering.IsPrefix (shift p.2 σ) (Z p.1)

theorem Occurs.at_start (h : Occurs σ Z p) (y : J) :
    y ∈ Z p.1 ↔ (σ y - p.2).val < (Z p.1).card := h y

theorem Occurs.coord (h : Occurs σ Z p) (o : Fin (Fintype.card J)) (y : J) :
    y ∈ Z p.1 ↔ Inside (Fintype.card J) (p.2 - o).val (Z p.1).card (σ y - o).val := by
  rw [h.at_start,← inside_iff,sub_sub_sub_cancel_right]

theorem Short.overlap (h : Short Z) (hr : Occurs σ Z r) (hp : Occurs σ Z p) :
    ∃ x < (Z r.1).card, Inside (Fintype.card J) (p.2 - r.2).val (Z p.1).card x := by
  obtain ⟨y,hy,hz⟩ := h.meets r.1 p.1
  exact ⟨_,(hr.at_start y).mp hy,(hp.coord r.2 y).mp hz⟩

def mark (Z : I → Finset J) (r p : I × Fin (Fintype.card J)) :=
  cut (Fintype.card J) (Z r.1).card (p.2 - r.2).val (Z p.1).card

theorem Short.mark_lt (h : Short Z) (hr : Occurs σ Z r) (hp : Occurs σ Z p) :
    mark Z r p < (Z r.1).card := by
  refine cut_lt (Fin.isLt _) (h.overlap hr hp) ?_
  by_cases hh : Z r.1 ⊆ Z p.1
  · exact .inl (by rw [h.anti _ _ hh])
  obtain ⟨y,hy,hz⟩ := not_subset.mp hh
  exact .inr ⟨_,(hr.at_start y).mp hy,mt (hp.coord r.2 y).mpr hz⟩

end Circle

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
