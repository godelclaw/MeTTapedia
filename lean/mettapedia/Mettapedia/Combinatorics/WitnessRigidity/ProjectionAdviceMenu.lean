import Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdviceCapacity

/-!
# Exact advice alphabet for a prescribed menu of projection targets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
open Finset
open scoped Classical

variable {I A : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {s t : Finset I} {i j : I} {δ : ℝ} {p : Response I}

def Covers (δ : ℝ) (s : Finset I) (menu : A → Response I) : Prop :=
  ∀ i ∈ s, ∃ a, threshold I δ ≤ score (menu a) i

variable [Fintype A]

theorem Covers.cost {menu : A → Response I} (h : Covers δ s menu) :
    s.card ≤ Fintype.card A * capacity I δ := by
  let L (a : A) := s.filter (fun i => threshold I δ ≤ score (menu a) i)
  have he : s ⊆ univ.biUnion L := by
    intro i hi
    obtain ⟨a,ha⟩ := h i hi
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hi,ha⟩⟩
  have hh (a) : Serves δ (L a) (menu a) := fun i hi => (mem_filter.mp hi).2
  have ht := ((card_le_card he).trans card_biUnion_le).trans
    (sum_le_sum (fun a _ => (hh a).limit))
  simpa using ht

theorem construct (h : s.card ≤ Fintype.card A * capacity I δ) :
    ∃ groups : A → Finset I, Covers δ s (fun a => maj (groups a)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥s ≤ Fintype.card (A × Fin (capacity I δ)) by simpa)
  let L (a : A) := s.filter (fun i => ∃ hi : i ∈ s, (e ⟨i,hi⟩).1 = a)
  have hh (a : A) : (L a).card ≤ capacity I δ := by
    let j (p : ↥(L a)) : ↥s := ⟨p.val,(mem_filter.mp p.property).1⟩
    have hj (p : ↥(L a)) : (e (j p)).1 = a := by
      obtain ⟨_,he⟩ := (mem_filter.mp p.property).2
      exact he
    have ht : Function.Injective (fun p => (e (j p)).2) := by
      intro p q hp
      exact Subtype.ext (congrArg (fun x : ↥s => x.val)
        (e.injective (Prod.ext ((hj p).trans (hj q).symm) hp)))
    simpa using Fintype.card_le_of_injective _ ht
  refine ⟨L,fun i hi => ?_⟩
  let a := (e ⟨i,hi⟩).1
  exact ⟨a,fits.mp (hh a) i (mem_filter.mpr ⟨hi,hi,rfl⟩)⟩

theorem menu_iff :
    (∃ menu : A → Response I, Covers δ s menu) ↔
      s.card ≤ Fintype.card A * capacity I δ := by
  constructor
  · rintro ⟨_,h⟩
    exact h.cost
  intro h
  obtain ⟨L,hL⟩ := construct h
  exact ⟨_,hL⟩

theorem deficit {menu : A → Response I} (h : Fintype.card A * capacity I δ < s.card) :
    ∃ i ∈ s, ∀ a, score (menu a) i < threshold I δ := by
  by_contra! hh
  exact h.not_ge (Covers.cost (menu := menu) hh)

end

end Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
