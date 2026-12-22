import MettapediaFourColor.LocalLadderCuts

/-! The two alternating sets of edges in a cap rail. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def xorSet {α : Type} [DecidableEq α] (A B : Finset α) := (A \ B) ∪ (B \ A)

theorem xor_size {α : Type} [DecidableEq α] (A B : Finset α) :
    (xorSet A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have x := Finset.card_sdiff_add_card_inter A B
  have y := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at y
  have d : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun _ m n =>
    (Finset.mem_sdiff.mp m).2 (Finset.mem_sdiff.mp n).1
  unfold xorSet
  rw [Finset.card_union_of_disjoint d]
  omega

theorem xor_lower {α : Type} [DecidableEq α] (A B : Finset α) :
    A.card ≤ B.card + (xorSet A B).card ∧ B.card ≤ A.card + (xorSet A B).card := by
  have a := Finset.card_le_card (show A ∩ B ⊆ A from Finset.inter_subset_left)
  have b := Finset.card_le_card (show A ∩ B ⊆ B from Finset.inter_subset_right)
  have := xor_size A B
  omega

def side (q : Bool) (y : Y k) : X k := if q then hi y else lo y
def tipX (k : ℕ) (q : Bool) : X k :=
  if q then ⟨0,by have := wide k; omega⟩ else ⟨m k-3,by have := wide k; omega⟩

theorem side_inj (q : Bool) : Function.Injective (side (k := k) q) := by
  intro i j
  cases q <;> simp [side,hi,lo,Fin.ext_iff]

theorem side_other (q : Bool) (y : Y k) : side q y ≠ tipX k q := by
  cases q <;> simp only [side,hi,lo,tipX,Fin.ext_iff,ne_eq,Bool.false_eq_true,ite_true,
    ite_false] <;> omega

theorem sides_cover (q : Bool) (x : X k) : (∃ y, side q y = x) ∨ x = tipX k q := by
  have := wide k
  cases q
  · by_cases s : x.val+3=m k
    · exact .inr (Fin.ext (by simp only [tipX,Bool.false_eq_true,ite_false]; omega))
    exact .inl ⟨⟨x.val,by omega⟩,rfl⟩
  by_cases z : x.val = 0
  · exact .inr (Fin.ext z)
  exact .inl ⟨⟨x.val-1,by omega⟩,Fin.ext (by simp only [side,hi,ite_true]; omega)⟩

def spread (P : Finset (X k)) (q : Bool) : Finset (Y k) :=
  Finset.univ.filter fun y => side q y ∈ P

def tipCount (P : Finset (X k)) (q : Bool) := if tipX k q ∈ P then 1 else 0
def tips (P : Finset (X k)) := tipCount P false + tipCount P true

theorem spread_count (P : Finset (X k)) (q : Bool) :
    (spread P q).card + tipCount P q = P.card := by
  have t : (spread P q).image (side q) = P.erase (tipX k q) := by
    ext x
    simp only [Finset.mem_image,spread,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_erase]
    constructor
    · rintro ⟨y,e,rfl⟩
      exact ⟨side_other _ _,e⟩
    rintro ⟨e,f⟩
    obtain ⟨y,rfl⟩ := (sides_cover q x).resolve_right e
    exact ⟨_,f,rfl⟩
  rw [← Finset.card_image_of_injective _ (side_inj q),t,tipCount]
  split
  · exact Finset.card_erase_add_one ‹_›
  rw [Finset.erase_eq_of_notMem ‹_›,Nat.add_zero]

def railCost (P : Finset (X k)) (D : Finset (Y k)) :=
  (xorSet (spread P false) D).card + (xorSet (spread P true) D).card

theorem no_split {P : Finset (X k)} {D : Finset (Y k)} (w : railCost P D = 0) :
    P = ∅ ∨ P = Finset.univ := by
  have same (q : Bool) : spread P q = D := by
    have d : xorSet (spread P q) D = ∅ :=
      Finset.card_eq_zero.mp (by cases q <;> unfold railCost at w <;> omega)
    ext y
    have a : y ∉ xorSet (spread P q) D := by simp [d]
    simp only [xorSet,Finset.mem_union,Finset.mem_sdiff] at a
    tauto
  have flat (y : Y k) : lo y ∈ P ↔ hi y ∈ P := by
    have e : y ∈ spread P false ↔ y ∈ spread P true := by rw [same,same]
    simpa [spread,side] using e
  have a : ∀ x : X k, x ∈ P ↔ tipX k true ∈ P := by
    intro x
    induction x using Fin.induction with
    | zero => rfl
    | succ i ih => exact (flat i).symm.trans ih
  by_cases u : tipX k true ∈ P
  · exact .inr (Finset.eq_univ_of_forall fun x => (a x).mpr u)
  exact .inl (Finset.eq_empty_iff_forall_notMem.mpr fun x e => u ((a x).mp e))

end
end FourColor.Augment.Local.Ladder
