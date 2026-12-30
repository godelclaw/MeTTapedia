import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionForce

/-!
# A local certificate needs just four rows with a possible overlap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I : Type} [Fintype I] {V A B : Finset (Finset I)}
variable {i x y : I} {d : ℕ} {u : Bool}


structure Shows (V : Finset (Finset I)) (i x : I) (A : Finset (Finset I)) : Prop where
  size : A.card = 2
  contains : ∀ T ∈ A, T ∈ V ∧ i ∈ T ∧ x ∈ T

omit [Fintype I] in
theorem Shows.sub (h : Shows V i x A) : A ⊆ shared V i x x := by
  intro T ht
  obtain ⟨hm,hi,hx⟩ := h.contains T ht
  exact in_shared.mpr ⟨hm,hi,.inl hx⟩

omit [Fintype I] in
theorem Shows.lower (h : Shows V i x A) : 2 ≤ joint V i x := by
  rw [← h.size,single]
  exact card_le_card h.sub

omit [Fintype I] in
theorem Shows.exactly (h : Shows V i x A) (he : joint V i x = 2) : shared V i x x = A := by
  rw [single] at he
  exact (eq_of_subset_of_card_le h.sub (he.le.trans h.size.ge)).symm

theorem Tight.certify [DecidableEq (Finset I)] (h : Tight V d) (hx : i ≠ x) (hy : i ≠ y) (hd : x ≠ y)
    (ha : Shows V i x A) (hb : Shows V i y B) (he : (A ∪ B).card = if u then 4 else 3) :
    Double V i x y d u := by
  have hh := h.forced hx hy hd ha.lower hb.lower
  refine ⟨hx,hy,hd,(weight_joint V i).symm.trans (h.degree i),hh,?_⟩
  have hs : shared V i x y = shared V i x x ∪ shared V i y y := by
    ext T
    simp only [in_shared,mem_union]
    tauto
  rw [ha.exactly (by rw [hh x hx]; simp [multiplicity]),
    hb.exactly (by rw [hh y hy]; simp [multiplicity])] at hs
  exact (congrArg Finset.card hs).trans he

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
