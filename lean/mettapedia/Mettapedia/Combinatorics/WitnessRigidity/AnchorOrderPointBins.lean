import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderBilinear

/-!
# An exact set of bins for triples of field elements
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

namespace Plane

variable {F : Type*} [Field F] {i j u : F}

variable [Fintype F]

abbrev Edges (F : Type*) [Fintype F] := ↥(univ : Finset F).offDiag

def edge (i j : F) : Edges F :=
  if h : i ≠ j then ⟨(i,j),by simp [h]⟩ else ⟨(0,1),by simp⟩

def bin (i j : F) (p : Pt F) : Edges F × F := (edge i j,value i j p)

theorem edges {a b : F} {p q : Pt F} (hi : i ≠ j) (ha : a ≠ b)
    (he : bin i j p = bin a b q) : i = a ∧ j = b := by
  have hh : edge i j = edge a b := (Prod.mk.inj he).1
  simpa [edge,hi,ha] using congrArg Subtype.val hh

theorem size (F : Type*) [Fintype F] :
    Fintype.card (Edges F × F) =
      Fintype.card F * (Fintype.card F-1) * Fintype.card F := by
  rw [Fintype.card_prod,Fintype.card_coe,offDiag_card,card_univ,Nat.mul_sub_one]

theorem points (F : Type*) [Fintype F] :
    Fintype.card (Pt F) = Fintype.card F ^ 3 := by
  simp [Pt]
  ring

theorem fit (F : Type*) [Fintype F] : Fintype.card (Edges F × F) ≤ Fintype.card (Pt F) := by
  rw [size,points,pow_succ,sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

def index (X : Type*) [Fintype X] : X ↪ ℕ :=
  (Fintype.equivFin X).toEmbedding.trans Fin.valEmbedding

variable [LinearOrder (Pt F)]

def paint (χ : Pt F × Pt F → Bool) (p q : Pt F) := χ (min p q,max p q)

def layout (χ : Pt F × Pt F → Bool) : Layout F (Pt F) where
  good i p q := p = q ∨ (paint χ p q = true ↔ side (index F) i p q)
  refl _ _ := .inl rfl
  sym := by
    intro i p q
    have hh : side (index F) i p q ↔ side (index F) i q p := ⟨swap _ _ _ _,swap _ _ _ _⟩
    rintro (he|he)
    · exact .inl he.symm
    right
    rw [← hh,← he]
    simp only [paint,min_comm p q,max_comm p q]
  swap := side (index F)
  sym_swap := swap _
  key := index _

theorem safe (χ : Pt F × Pt F → Bool) (A : ℝ) :
    Safe ((layout χ).frame.price A 1) bin := by
  intro i j a b p q hi ha he
  obtain ⟨rfl,rfl⟩ := edges hi ha he
  rcases eq_or_ne p q with rfl|hp
  · exact .inl ⟨rfl,rfl⟩
  have ho := opposite (index F) hi hp (Prod.mk.inj he).2
  have hg : (layout χ).good i p q ↔ ¬ (layout χ).good j p q := by
    simp only [layout,hp,false_or,ho]
    tauto
  right
  rw [(layout χ).paired hp hg ho]
  norm_num

end Plane

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
