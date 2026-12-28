import Mettapedia.Combinatorics.WitnessRigidity.SkipProgramLower

/-!
# The simple bipartite graph of a permutation of ports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


abbrev Port := Fin 100
abbrev Slot (V : Type*) := V × Port
abbrev Vertex (V : Type*) := V ⊕ V
abbrev Wiring (V : Type*) := Equiv.Perm (Slot V)

def adj (σ : Wiring V) : Vertex V → Vertex V → Prop
  | .inl v, .inr w => ∃ j, (σ (v,j)).1 = w
  | .inr w, .inl v => ∃ j, (σ (v,j)).1 = w
  | _, _ => False

def color : Vertex V → Bool
  | .inl _ => false
  | .inr _ => true

theorem symmetry (σ : Wiring V) (x y : Vertex V) : adj σ x y → adj σ y x := by
  cases x <;> cases y <;> simp [adj]

theorem sides (σ : Wiring V) : Across (adj σ) color := by
  intro i j
  cases i <;> cases j <;> simp [color,adj]

variable [Fintype V]

theorem degree (σ : Wiring V) (x : Vertex V) : (nb (adj σ) x).card ≤ 100 := by
  cases x with
  | inl v =>
    let f (j : Port) : Vertex V := .inr (σ (v,j)).1
    have hh : nb (adj σ) (.inl v) ⊆ univ.image f := by
      intro i hi
      have he := mem_nb.mp hi
      cases i with
      | inl _ => exact False.elim he
      | inr w =>
        obtain ⟨j,rfl⟩ := he
        exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    exact (card_le_card hh).trans (card_image_le.trans_eq (by simp [Port]))
  | inr w =>
    let f (j : Port) : Vertex V := .inl (σ.symm (w,j)).1
    have hh : nb (adj σ) (.inr w) ⊆ univ.image f := by
      intro i hi
      have he := mem_nb.mp hi
      cases i with
      | inr _ => exact False.elim he
      | inl v =>
        obtain ⟨j,rfl⟩ := he
        exact mem_image.mpr ⟨(σ (v,j)).2,mem_univ _,by simp [f]⟩
    exact (card_le_card hh).trans (card_image_le.trans_eq (by simp [Port]))

def slots (T : Finset V) := T ×ˢ (univ : Finset Port)

omit [Fintype V] in
theorem slot_count (T : Finset V) : (slots T).card = 100 * T.card := by
  simp [slots,Port,mul_comm]

theorem half (σ : Wiring V) : Half (adj σ) := by
  intro K hk
  have hh : Disjoint ((slots K.toLeft).image σ) (slots K.toRight) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨⟨v,j⟩,hv,rfl⟩ := mem_image.mp hp
    exact hk _ (mem_toLeft.mp (mem_product.mp hv).1)
      _ (mem_toRight.mp (mem_product.mp hq).1) ⟨j,rfl⟩
  have he := card_le_univ ((slots K.toLeft).image σ ∪ slots K.toRight)
  rw [card_union_of_disjoint hh,card_image_of_injective _ σ.injective,
    slot_count,slot_count,← Nat.left_distrib,card_toLeft_add_card_toRight] at he
  simp only [Slot,Vertex,Fintype.card_prod,Port,Fintype.card_fin,Fintype.card_sum] at *
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
