import Mettapedia.Combinatorics.WitnessRigidity.MarkedWidthCut

/-!
# Only seed sites outside the marks cost a fraction of the family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
open Finset DynamicCover Profile ForestCut MarkedLists MarkedTable Priced
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s : Finset V} {v : V}
open MenuForce
variable {L D : Finset (V → Colour)} {P : (V → Colour) → Prop} {x y : V → Colour}

def Separates (A : Finset V) (D : Finset (V → Colour)) :=
  ∀ y ∈ D, ∃ w : Menu A, ∀ z ∈ D, test A (fun _ => True) w z ↔ z = y

theorem fixed_tag (h : Seed D s) (hy : y ∈ D) (A : Finset V) :
    ∃ b, Isolate (D.filter fun z => tag A z = tag A y) (A ∪ s) y b := by
  obtain ⟨x,yes,only⟩ := h y hy
  let b := fun i => if i ∈ s then x i else shade (y i) true
  refine ⟨b,?_,?_⟩
  · intro i _
    by_cases hi : i ∈ s
    · simpa [b,hi] using yes i hi
    simpa [b,hi] using Ne.symm ((shade_range (y i) _).mpr ⟨true,rfl⟩)
  intro z hz ok
  obtain ⟨mem,eq⟩ := mem_filter.mp hz
  have rest : Avoid z x s := by
    intro i hi
    simpa [b,hi] using ok i (mem_union_right A hi)
  intro i hi
  rcases mem_union.mp hi with a | b
  · exact congrFun eq ⟨i,a⟩
  exact only z mem rest i b

theorem pin_test (y z : V → Colour) (x : V → Colour) :
    test A (fun _ => True) (pin (tag A y) (x,fun _ => false)) z ↔
      tag A z = tag A y ∧ ∀ i ∉ A, z i ≠ x i := by
  rw [test_split,admits_pin,true_and]
  change (_ ∧ ∀ i, _ ≠ tail A (put (tag A y) (tail A x)) i) ↔ _
  rw [tail_put]
  exact and_congr_right (fun _ =>
    ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h _ i.property⟩)

variable [Fintype V]

theorem separate (h : Expose D (A ∪ s)) (start : Seed D s) : Separates A D := by
  intro y hy
  let G := D.filter (fun z => tag A z = tag A y)
  have here : y ∈ G := mem_filter.mpr ⟨hy,rfl⟩
  obtain ⟨b,hb⟩ := fixed_tag start hy A
  obtain ⟨w,ok,only⟩ := (h.restrict (filter_subset _ _)).close here Subset.rfl hb
  refine ⟨pin (tag A y) (w,fun _ => false),fun z hz => ?_⟩
  rw [pin_test]
  constructor
  · rintro ⟨eq,diff⟩
    have mem : z ∈ G := mem_filter.mpr ⟨hz,eq⟩
    have good : Avoid z w univ := by
      intro i hi
      by_cases marked : i ∈ A
      · rw [show z i = y i from congrFun eq ⟨i,marked⟩]
        exact ok i hi
      exact diff i marked
    exact funext fun i => only z mem good i (mem_univ i)
  rintro rfl
  exact ⟨rfl,fun i _ => ok i (mem_univ i)⟩

theorem weighted (h : Expose L (A ∪ s)) (weight : (V → Colour) → ℕ) :
    ∃ D ⊆ L, Separates A D ∧ 2^s.card * ∑ y ∈ L, weight y ≤ 3^s.card * ∑ y ∈ D, weight y := by
  obtain ⟨D,sub,⟨_,avoid⟩,le⟩ := retain L weight s
  exact ⟨D,sub,separate (h.restrict sub) (seed_of_avoid avoid),le⟩

end Mettapedia.Combinatorics.WitnessRigidity.MarkedWidth
