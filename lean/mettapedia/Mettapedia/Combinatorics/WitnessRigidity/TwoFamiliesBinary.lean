import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesShorter

/-!
# Compiling binary tests from four patterns on each pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open Circle

variable [Fintype J] {Z : I → Finset J}


structure Patterns (G : Finset (Finset I)) : Prop where
  both : ∀ i j : I, i ≠ j → ∃ S ∈ G, i ∈ S ∧ j ∈ S
  diff : ∀ i j : I, i ≠ j → ∃ S ∈ G, i ∈ S ∧ j ∉ S
  neither : ∀ i j : I, i ≠ j → ∃ S ∈ G, i ∉ S ∧ j ∉ S

theorem Patterns.bits (h : Patterns G) (hn : i ≠ j) (p q : Prop) :
    ∃ S ∈ G, (i ∈ S ↔ p) ∧ (j ∈ S ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp,hq,iff_true,iff_false]
  · exact h.both _ _ hn
  · exact h.diff _ _ hn
  · obtain ⟨S,hs,hj,hi⟩ := h.diff _ _ hn.symm
    exact ⟨_,hs,hi,hj⟩
  exact h.neither _ _ hn

variable [Fintype I]

theorem Patterns.covers (h : Patterns G) (hi : 2 ≤ Fintype.card I) : ArrayCovers G 2 := by
  intro X Y hd hh
  have hc := (card_union_le X Y).trans hh
  obtain ⟨R,hs,_,hr⟩ := exists_subsuperset_card_eq (subset_univ (X ∪ Y)) hc
    (by simpa using hi)
  obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp hr
  obtain ⟨S,he,hx,hy⟩ := h.bits hn (i ∈ X) (j ∈ X)
  have ht : ∀ x ∈ X ∪ Y, x ∈ S ↔ x ∈ X := by
    intro x h'
    rcases mem_insert.mp (hs h') with rfl|hx'
    · exact hx
    rwa [mem_singleton.mp hx']
  exact ⟨S,he,fun _ ha => (ht _ (mem_union_left _ ha)).mpr ha,disjoint_right.mpr
    fun _ ha hb => disjoint_right.mp hd ha ((ht _ (mem_union_right _ ha)).mp hb)⟩

def binaryRows (Z : I → Finset J) := univ.image (columnsToRows Z)

theorem binary_le (Z : I → Finset J) : (binaryRows Z).card ≤ Fintype.card J :=
  card_image_le.trans (card_univ.le)

omit [Fintype J] in
theorem binary_entry {y : J} : i ∈ columnsToRows Z y ↔ y ∈ Z i := by
  simp [columnsToRows]

theorem binary_diff (hz : Function.Injective Z) (hw : ∀ i, (Z i).card = k)
    (hn : i ≠ j) : ∃ S ∈ binaryRows Z, i ∈ S ∧ j ∉ S := by
  have hh : ¬ Z i ⊆ Z j := fun h =>
    hn (hz (eq_of_subset_of_card_le h (by rw [hw,hw])))
  obtain ⟨y,hi,hj⟩ := not_subset.mp hh
  exact ⟨_,mem_image_of_mem _ (mem_univ y),binary_entry.mpr hi,mt binary_entry.mp hj⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
