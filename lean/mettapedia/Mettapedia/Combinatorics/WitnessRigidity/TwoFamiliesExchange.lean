import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesIncidence

/-!
# An exchange that preserves distinct columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

namespace Balance

variable {x y z : J} {Z : I → Finset J}

def swapped (x y : J) (L : Finset J) := L.map (Equiv.swap x y).toEmbedding

theorem swap_mem : z ∈ swapped x y L ↔ Equiv.swap x y z ∈ L := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    simpa using ha
  intro h
  exact mem_map.mpr ⟨_,h,by simp⟩

theorem swap_inj (x y : J) : Function.Injective (swapped x y) :=
  Finset.map_injective _

theorem swap_fix (hx : x ∈ L) (hy : y ∈ L) : swapped x y L = L := by
  ext z
  rw [swap_mem]
  by_cases h : z = x
  · simp [h,hx,hy]
  by_cases h' : z = y
  · simp [h',hx,hy]
  simp [Equiv.swap_apply_def,h,h']

structure Fresh (Z : I → Finset J) (x y : J) (i : I) : Prop where
  first : x ∈ Z i
  second : y ∉ Z i
  outside : ∀ j, swapped x y (Z i) ≠ Z j

variable [Fintype I]

theorem exchange (hz : Function.Injective Z)
    (h : (columnsToRows Z y).card < (columnsToRows Z x).card) :
    ∃ i, Fresh Z x y i := by
  by_contra hn
  have hs : (columnsToRows Z x).image (swapped x y ∘ Z) ⊆ (columnsToRows Z y).image Z := by
    intro S hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    have hx := binary_entry.mp hi
    have he : ∃ j, swapped x y (Z i) = Z j := by
      by_cases hy : y ∈ Z i
      · exact ⟨i,swap_fix hx hy⟩
      by_contra! hh
      exact hn ⟨i,hx,hy,hh⟩
    obtain ⟨j,hj⟩ := he
    exact mem_image.mpr ⟨j,binary_entry.mpr (by rw [← hj,swap_mem]; simpa using hx),hj.symm⟩
  have he := card_le_card hs
  rw [card_image_of_injective _ ((swap_inj x y).comp hz),card_image_of_injective _ hz] at he
  exact h.not_ge he

end Balance

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
