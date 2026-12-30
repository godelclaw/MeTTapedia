import Mettapedia.Combinatorics.WitnessRigidity.TriggerSaturation

/-!
# Equality for every hereditary test of singleton hits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

omit [Fintype I] in
theorem no_back (h : back F i = ∅) : F = front F i := by
  ext T
  rw [mem_front]
  exact ⟨fun ht => ⟨ht,fun hi => notMem_empty _ (h ▸ erase_back ht hi)⟩,And.left⟩

omit [Fintype I] in
theorem two_sides (hf : front F i = R.powerset) (hb : front F i = back F i) :
    F = (insert i R).powerset := by
  ext T
  by_cases ht : i ∈ T
  · have hh : T ∈ F ↔ T.erase i ∈ back F i := by
      rw [mem_back,insert_erase ht]
      exact (and_iff_left (notMem_erase _ _)).symm
    rw [hh,← hb,hf,mem_powerset,mem_powerset]
    constructor
    · intro he j hj
      by_cases h : j = i
      · exact mem_insert.mpr (.inl h)
      exact mem_insert_of_mem (he (mem_erase.mpr ⟨h,hj⟩))
    intro he j hj
    exact (mem_insert.mp (he (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  have hh : T ∈ F ↔ T ∈ front F i := by simp [mem_front,ht]
  rw [hh,hf,mem_powerset,mem_powerset]
  exact ⟨fun h => h.trans (subset_insert _ _),fun h j hj =>
    (mem_insert.mp (h hj)).resolve_left fun he => ht (he ▸ hj)⟩

theorem rigid_on (S : Finset I) : RigidOn S := by
  induction S using Finset.induction_on with
  | empty =>
    intro F H _ h₀ h
    obtain ⟨T,ht⟩ := h.nonempty h₀
    have hu := subset_empty.mp (mem_powerset.mp (h.inside ht))
    refine ⟨∅,⟨Subset.refl _,fun _ hi => (notMem_empty _ hi).elim⟩,
      Subset.antisymm h.inside ?_⟩
    rw [powerset_empty,singleton_subset_iff,← hu]
    exact ht
  | @insert i S hi ih =>
    intro F H hh h₀ h
    have he := h.exact hi hh
    obtain ⟨R,hr,hf⟩ := ih _ _ hh h₀ he.low
    rcases he.saturate hi hh h₀ ih with ⟨hb,hp⟩|hb
    · refine ⟨R,⟨hr.1.trans (subset_insert _ _),?_⟩,(no_back hb).trans hf⟩
      intro j hj hu
      exact hr.2 _ ((mem_insert.mp hj).resolve_left (fun h => hp (h ▸ hu))) hu
    refine ⟨insert i R,⟨insert_subset_insert _ hr.1,?_⟩,two_sides hf hb⟩
    intro j hj hu
    rcases mem_insert.mp hj with rfl|hs
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (hr.2 j hs hu)

theorem equality (hf : F ⊆ S.powerset) (hh : Antitone H) (h₀ : H ∅) :
    total S F H = total S S.powerset H ↔
      ∃ R ⊆ S, (∀ i ∈ S, H {i} → i ∈ R) ∧ F = R.powerset := by
  rw [full]
  constructor
  · intro h
    obtain ⟨R,hr,hR⟩ := rigid_on S F H hh h₀ ⟨hf,h⟩
    exact ⟨R,hr.1,hr.2,hR⟩
  rintro ⟨R,hs,hh',rfl⟩
  exact Supports.equality ⟨hs,hh'⟩ hh

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
