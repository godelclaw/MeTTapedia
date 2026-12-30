import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveEquality

/-!
# A family of oracles obtained from a proper downset
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}


structure Down (S : Finset I) (G : Finset (Finset I)) : Prop where
  sub : G ⊆ S.powerset
  zero : ∅ ∈ G
  top : S ∉ G
  mono : ∀ {Y D}, Y ∈ G → D ⊆ Y → D ∈ G

def upper (S : Finset I) (G : Finset (Finset I)) := insert ∅ (S.powerset \ G)

theorem upper_in (S : Finset I) (G : Finset (Finset I)) :
    upper S G ⊆ S.powerset :=
  insert_subset (mem_powerset.mpr (empty_subset _)) sdiff_subset

theorem upper_size (h : Down S G) :
    (upper S G).card + G.card = 2^S.card + 1 := by
  have hn : ∅ ∉ S.powerset \ G := fun h' => (mem_sdiff.mp h').2 h.zero
  rw [upper,card_insert_of_notMem hn,add_right_comm,card_sdiff_add_card_eq_card h.sub,
    card_powerset]

theorem Down.fixed_mem (h : Down S G) (hj : J ⊆ S) (hne : J ≠ S)
    (hf : Fixed (upper S G) J) : J ∈ interior S G := by
  have he (i) (hi : i ∈ S) (hn : i ∉ J) : insert i J ∈ G := by
    by_contra ht
    have hu : insert i J ∈ upper S G := mem_insert_of_mem
      (mem_sdiff.mpr ⟨mem_powerset.mpr (insert_subset hi hj),ht⟩)
    exact hn (hf _ hu i (mem_insert_self _ _) (by simp [hn]))
  obtain ⟨i,hi,hn⟩ := not_subset.mp (fun ht => hne (Subset.antisymm hj ht))
  have hg := h.mono (he i hi hn) (subset_insert i J)
  refine mem_interior.mpr ⟨hg,fun j hh => ⟨?_,h.mono hg (erase_subset _ _)⟩⟩
  by_cases hm : j ∈ J
  · rwa [insert_eq_of_mem hm]
  exact he j hh hm

theorem Down.mem_fixed (h : Down S G) (hj : J ∈ interior S G) :
    Fixed (upper S G) J := by
  intro E he i hi ht
  rcases mem_insert.mp he with rfl|hu
  · exact (notMem_empty _ hi).elim
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hu
  exfalso
  apply hn
  apply h.mono ((mem_interior.mp hj).2 i (mem_powerset.mp hs hi)).1
  intro j hh
  by_cases ha : j = i
  · exact mem_insert.mpr (.inl ha)
  exact mem_insert_of_mem (ht (mem_erase.mpr ⟨ha,hh⟩))

theorem Down.stable (h : Down S G) :
    stableSets S (upper S G) = insert S (interior S G) := by
  ext J
  rw [mem_stable,mem_insert]
  constructor
  · exact fun ⟨hj,hf⟩ => or_iff_not_imp_left.mpr fun hn => h.fixed_mem hj hn hf
  rintro (rfl|hi)
  · exact ⟨Subset.refl _,fixed_support (upper_in _ _)⟩
  exact ⟨mem_powerset.mp (h.sub (mem_interior.mp hi).1),h.mem_fixed hi⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
