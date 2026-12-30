import Mettapedia.Combinatorics.WitnessRigidity.TriggerSubcube

/-!
# How singleton hits behave when a site is removed
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

def front (F : Finset (Finset I)) (i : I) := F.filter fun T => i ∉ T

def back (F : Finset (Finset I)) (i : I) :=
  (F.filter fun T => i ∈ T).image (fun T => T.erase i)

def apart (F : Finset (Finset I)) (E : Finset I) := ∃ T ∈ F, Disjoint E T

theorem mem_front : T ∈ front F i ↔ T ∈ F ∧ i ∉ T := mem_filter

theorem mem_back : T ∈ back F i ↔ insert i T ∈ F ∧ i ∉ T := by
  constructor
  · intro h
    obtain ⟨U,hu,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hi⟩ := mem_filter.mp hu
    rw [insert_erase hi]
    exact ⟨hu,notMem_erase _ _⟩
  rintro ⟨h,hi⟩
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,mem_insert_self _ _⟩,erase_insert hi⟩

theorem smaller (hf : F ⊆ (insert i S).powerset) : front F i ∪ back F i ⊆ S.powerset := by
  intro T ht
  apply mem_powerset.mpr
  have hh : T ⊆ insert i S ∧ i ∉ T := by
    rcases mem_union.mp ht with h|h
    · exact ⟨mem_powerset.mp (hf (mem_front.mp h).1),(mem_front.mp h).2⟩
    exact ⟨(subset_insert _ _).trans (mem_powerset.mp (hf (mem_back.mp h).1)),(mem_back.mp h).2⟩
  exact fun j hj => (mem_insert.mp (hh.1 hj)).resolve_left (fun h => hh.2 (h ▸ hj))

theorem erase_back (ht : T ∈ F) (hi : i ∈ T) : T.erase i ∈ back F i :=
  mem_image.mpr ⟨_,mem_filter.mpr ⟨ht,hi⟩,rfl⟩

theorem ignore (hi : i ∉ E) (F : Finset (Finset I)) :
    hits F E = hits (front F i ∪ back F i) E := by
  have he (T : Finset I) : E ∩ insert i T = E ∩ T := by
    ext j
    by_cases hj : j = i <;> simp [hi,hj]
  ext j
  rw [hit,hit]
  constructor
  · rintro ⟨T,ht,h⟩
    by_cases hu : i ∈ T
    · exact ⟨_,mem_union_right _ (erase_back ht hu),by rwa [← he,insert_erase hu]⟩
    exact ⟨T,mem_union_left _ (mem_front.mpr ⟨ht,hu⟩),h⟩
  rintro ⟨T,ht,h⟩
  rcases mem_union.mp ht with h'|h'
  · exact ⟨T,(mem_front.mp h').1,h⟩
  exact ⟨_,(mem_back.mp h').1,(he T).trans h⟩

theorem insert_front (F : Finset (Finset I)) (E : Finset I) (i : I) :
    hits (front F i) E ⊆ hits F (insert i E) := by
  intro j hj
  obtain ⟨T,ht,h⟩ := hit.mp hj
  obtain ⟨ht,hi⟩ := mem_front.mp ht
  refine hit.mpr ⟨_,ht,Eq.trans ?_ h⟩
  ext j
  by_cases he : j = i <;> simp [he,hi]

theorem insert_back (h : apart (back F i) E) : i ∈ hits F (insert i E) := by
  obtain ⟨T,ht,hd⟩ := h
  refine hit.mpr ⟨_,(mem_back.mp ht).1,?_⟩
  ext j
  by_cases hj : j = i
  · simp [hj]
  simp [hj]
  exact fun h => disjoint_left.mp hd h

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
