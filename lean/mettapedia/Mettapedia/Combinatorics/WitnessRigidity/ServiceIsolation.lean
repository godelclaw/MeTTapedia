import Mettapedia.Combinatorics.WitnessRigidity.ServiceFilters

/-!
# Localized edits of isolating filters on product instances
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling Isolation
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} {n m : ℕ} {R : X → Y → Prop}
variable {F H : Z → Finset Y} {k : ℚ}

variable [Fintype X] [Fintype Z] [Fintype Y]

/-- The input type consists of the promised rows. -/
def ListImproves (R : X → Y → Prop) (F H : Z → Finset Y) (k : ℚ) :=
  Better (successes R F) (successes R H) k

omit [Fintype X] [Fintype Z] in
theorem edited_valid (hF : Valid R F) (he : successes R F ≤ successes R H)
    (σ : Policy n Z) : Valid (joint n R) (editedList F H σ) := by
  rintro x ⟨y,hy⟩
  choose z hz using fun i => hF (x i) ⟨y i,hy i⟩
  refine ⟨z,?_⟩
  change successes (joint n R) (editedList F H σ) x z
  rw [edited_success he]
  exact fun i => Or.inl (hz i)

omit [Fintype X] [Fintype Z] in
theorem only_edited {σ : Policy n Z} {z : Fin n → Z} (hz : σ z = none) :
    editedList F H σ z = copies n F z := by
  ext y
  simp [editedList,box,copies,hz]

theorem isolate_local (hr : ∀ x, ∃ y, R x y) (hF : Valid R F)
    (he : successes R F ≤ successes R H) (hk : 0 < k)
    (hb : ListImproves (joint n R) (copies n F) (copies n H) k) :
    ∃ σ : Policy n Z, (edits σ).card ≤ limit n (Fintype.card Z) ∧ Localized σ ∧
      Valid (joint n R) (editedList F H σ) ∧
      ListImproves (joint n R) (copies n F) (editedList F H σ) k := by
  simp only [ListImproves,copies_success] at hb
  obtain ⟨σ,hσ,hl,hh⟩ := full_local (fun x => hF x (hr x)) he hk hb
  refine ⟨σ,hσ,hl,edited_valid hF he σ,?_⟩
  rwa [ListImproves,copies_success,edited_success he]

def ListCost (R : X → Y → Prop) (F H : Z → Finset Y) (k : ℚ) (n m : ℕ) :=
  ∃ σ : Policy n Z, (edits σ).card ≤ m ∧
    ListImproves (joint n R) (copies n F) (editedList F H σ) k

def BaseCost (R : X → Y → Prop) (F H : Z → Finset Y) (k : ℚ) (n m : ℕ) :=
  ∃ G : Finset Z, G.card ≤ m ∧
    ListImproves (joint n R) (copies n F) (copies n (replaceBase F H G)) k

theorem list_iff (he : successes R F ≤ successes R H) :
    ListCost R F H k n m ↔ Indexed (successes R F) (successes R H) k n m := by
  simp only [ListCost,Indexed,ListImproves,copies_success,edited_success he]

theorem base_iff (he : successes R F ≤ successes R H) :
    BaseCost R F H k n m ↔ SharedCost (successes R F) (successes R H) k n m := by
  simp only [BaseCost,SharedCost,ListImproves,copies_success,replace_success he]

theorem list_to_base (hr : ∀ x, ∃ y, R x y) (hF : Valid R F)
    (he : successes R F ≤ successes R H) (hk : 0 < k) (hi : ListCost R F H k n m) :
    BaseCost R F H k n m :=
  (base_iff he).mpr (indexed_shared (fun x => hF x (hr x)) hk.le ((list_iff he).mp hi))

theorem base_to_list (hr : ∀ x, ∃ y, R x y) (hF : Valid R F)
    (he : successes R F ≤ successes R H) (hk : 0 < k) (hg : BaseCost R F H k n m) :
    0 < m ∧ ListCost R F H k n (max m 2) := by
  rw [list_iff he]
  exact shared_indexed (fun x => hF x (hr x)) hk ((base_iff he).mp hg)

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
