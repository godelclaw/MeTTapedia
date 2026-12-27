import Mettapedia.Combinatorics.WitnessRigidity.MarkedWidthSeed

/-!
# A mark in each component yields the entire column count
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
open Finset DynamicCover Profile ForestCut MarkedLists MarkedTable Priced
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s : Finset V} {v : V}
variable [Fintype V] {K : Type*} [Field K]
open MenuForce
variable {L D : Finset (V → Colour)} {P : (V → Colour) → Prop} {x y : V → Colour}

theorem Separates.width (h : Separates A D) (sub : ∀ z ∈ D, P z) :
    D.card ≤ freeWidth (test A P) univ := by
  choose f hf using fun y : ↥D => h y y.property
  have law (i j : ↥D) : test A P (f i) j ↔ i = j := by
    have e := hf i j j.property
    simp only [test,sub _ j.property,true_and] at e ⊢
    exact e.trans (by simp [eq_comm])
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  apply free_iff.mpr
  refine ⟨fun i => f (e i),fun j => (e j).val,?_,fun _ => mem_univ _,
    fun i => (law _ _).mpr rfl,fun _ _ _ a => e.injective ((law _ _).mp a)⟩
  intro i j eq
  apply e.injective
  apply (law _ _).mp
  rw [show f (e i) = f (e j) from eq]
  exact (law _ _).mpr rfl

theorem expose_bound (h : Expose L (A ∪ s)) (sub : ∀ z ∈ L, P z) :
    2^s.card * L.card ≤ 3^s.card * freeWidth (test A P) univ := by
  obtain ⟨D,sm,test,le⟩ := weighted h (fun _ => 1)
  simp at le
  exact le.trans (Nat.mul_le_mul_left _ (test.width (fun z hz => sub z (sm hz))))

theorem reach (h : Reaches E (A ∪ s)) (proper : ∀ y, P y → Proper E y) :
    2^s.card * hits P ≤ 3^s.card * freeWidth (test A P) univ :=
  expose_bound (L := univ.filter P) (h.expose fun y hy => proper y (mem_filter.mp hy).2)
    (fun _ hy => (mem_filter.mp hy).2)

theorem covered (h : Reaches E A) (proper : ∀ y, P y → Proper E y) :
    hits P ≤ freeWidth (test A P) univ := by
  have r : Reaches E (A ∪ ∅) := by simpa
  simpa only [card_empty,pow_zero,one_mul] using reach r proper

theorem rank_all (h : Reaches E A) (proper : ∀ y, P y → Proper E y)
    (K : Type*) [Field K] : (table K (test A P)).rank = hits P := by
  refine le_antisymm (rank_columns _ P (fun w z nz => ((fits_table K _ w z).mp nz).1)) ?_
  exact (covered h proper).trans (MenuForce.compare (fits_table K _))

theorem ordered_all (h : Reaches E A) (proper : ∀ y, P y → Proper E y)
    {B : Type*} [LinearOrder B] (p : Menu A → B) :
    width (test A P) (fixed p) univ = hits P :=
  le_antisymm ((SpokeFit.ordered_bound (fits_table ℚ _) p).trans_eq (rank_all h proper ℚ))
    ((covered h proper).trans (price_mono _))

end Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
