import Mettapedia.Combinatorics.WitnessRigidity.PriorityGap

/-!
# First k failures, conditioning and solution counts

One observer asks for each of the first k failures by priority.
A second asks for the first after ignoring fewer than k names.
They determine each other. In particular any weighted sum over
the surviving states is preserved after such deletions.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {I X : Type*} [LinearOrder I] {B : I → X → Prop} {D E : Set X}
  {S T U A : Finset I} {x : X} {i j : I} {k m : ℕ}

open scoped Classical

noncomputable def before (B : I → X → Prop) (S : Finset I) (x : X) (i : I) :=
  S.filter (fun j => j < i ∧ B j x)

def Reports (B : I → X → Prop) (k : ℕ) (S : Finset I) (x : X) (i : I) :=
  i ∈ S ∧ B i x ∧ (before B S x i).card < k

theorem first_iff :
    First B S A x i ↔ i ∈ S ∧ i ∉ A ∧ B i x ∧ before B S x i ⊆ A := by
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,?_⟩,?_⟩
  · intro j hj
    obtain ⟨e,g,v⟩ := mem_filter.mp hj
    exact (h.earlier e g v).1
  rintro ⟨hi,ha,b,c⟩
  refine ⟨hi,ha,b,?_⟩
  intro j hj ne u
  exact le_of_not_gt (fun e => ne (c (mem_filter.mpr ⟨hj,e,u⟩)))

theorem reports_iff :
    Reports B k S x i ↔ ∃ A : Finset I, A.card < k ∧ First B S A x i := by
  refine ⟨fun h => ⟨_,h.2.2,first_iff.mpr ⟨h.1,?_,h.2.1,Subset.refl _⟩⟩,?_⟩
  · simp [before]
  rintro ⟨A,ha,g⟩
  exact ⟨g.1,g.2.2.1,(card_le_card (first_iff.mp g).2.2.2).trans_lt ha⟩

theorem core_reports :
    i ∈ core B D k S ↔ ∃ x ∈ D, Reports B k S x i := by
  simp only [mem_core,reports_iff]

theorem reports_first (ha : A.card < k) :
    First B S A x i ↔ Reports B k S x i ∧ i ∉ A ∧
      ∀ j, Reports B k S x j → j ∉ A → i ≤ j := by
  refine ⟨fun h => ⟨reports_iff.mpr ⟨_,ha,h⟩,h.2.1,?_⟩,?_⟩
  · exact fun j p a => h.2.2.2 j p.1 a p.2.1
  rintro ⟨h,keep,g⟩
  obtain ⟨j,f⟩ := exists_first h.1 keep h.2.1
  have eq := le_antisymm (g j (reports_iff.mpr ⟨_,ha,f⟩) f.2.1)
    (f.2.2.2 _ h.1 keep h.2.1)
  rwa [eq]

theorem preserves_reports :
    Preserves B D k S T ↔ ∀ x ∈ D, ∀ i, Reports B k S x i ↔ Reports B k T x i := by
  constructor
  · intro h x hx i
    rw [reports_iff,reports_iff]
    exact exists_congr fun A => and_congr_right (fun ha => h x hx A ha i)
  intro h x hx A ha i
  simp only [reports_first ha,h x hx]

theorem first_none :
    (∀ i, ¬ First B S A x i) ↔ ∀ i ∈ S \ A, ¬ B i x := by
  refine ⟨fun h i hi b => ?_,fun h i g => h i (mem_sdiff.mpr ⟨g.1,g.2.1⟩) g.2.2.1⟩
  obtain ⟨j,r⟩ := exists_first (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 b
  exact h j r

theorem Preserves.survivors (h : Preserves B D k S T)
    (sub : E ⊆ D) (ha : A.card < k) :
    solutions B E (S \ A) = solutions B E (T \ A) := by
  ext x
  apply and_congr_right
  intro hx
  simp only [← first_none,h x (sub hx) A ha]

noncomputable def total [Fintype X] {R : Type*} [AddCommMonoid R]
    (w : X → R) (G : Set X) := ∑ x ∈ univ.filter (fun x => x ∈ G), w x

theorem Preserves.weighted [Fintype X] {R : Type*} [AddCommMonoid R]
    (h : Preserves B D k S T) (sub : E ⊆ D) (ha : A.card < k) (w : X → R) :
    total w (solutions B E (S \ A)) = total w (solutions B E (T \ A)) := by
  rw [h.survivors sub ha]

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
