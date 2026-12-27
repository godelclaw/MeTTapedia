import Mettapedia.Combinatorics.WitnessRigidity.SchurCutDetection

/-!
# Independent coordinate sets and their extensions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def Free (A : Code I) (s : Finset I) := dim A s = s.card

omit [Fintype I] in
theorem free_empty (A : Code I) : Free A ∅ := by
  exact le_antisymm (dim_card A _) (by simp)

theorem Free.size (h : Free A s) : s.card ≤ Rank A :=
  h ▸ dim_le A s

theorem Free.insert (h : Free A s) (det : Detect A s i) : Free A (insert i s) := by
  unfold Free
  rw [det.gain,card_insert_of_notMem det.fresh,h]

theorem Free.pick (h : Free A s) (hi : i ∈ s) : Detect A (s.erase i) i := by
  rw [detect_iff,insert_erase hi,h]
  exact (dim_card _ _).trans_lt (card_erase_lt_of_mem hi)

theorem free_iff : Free A s ↔ ∀ i ∈ s, Detect A (s.erase i) i := by
  refine ⟨fun h _ m => h.pick m,?_⟩
  induction s using Finset.induction_on with
  | empty => exact fun _ => free_empty _
  | @insert j s no ih =>
    intro h
    have d := h j (mem_insert_self _ _)
    rw [erase_insert no] at d
    refine Free.insert (ih ?_) d
    intro i hi
    exact (h i (mem_insert_of_mem hi)).shrink (erase_subset_erase _ (subset_insert _ _))

theorem Free.sub (h : Free A t) (st : s ⊆ t) : Free A s :=
  free_iff.mpr fun _ hi => (h.pick (st hi)).shrink (erase_subset_erase _ st)

omit [Fintype I] in
theorem dim_bound (a : A ≤ B) (s : Finset I) : dim A s ≤ dim B s := mono (map_mono a)

omit [Fintype I] in
theorem Free.up (h : Free A s) (le : A ≤ B) : Free B s :=
  le_antisymm (dim_card _ _) (h ▸ dim_bound le s)

theorem dim_eq_of_depend (h : ¬Detect A s i) : dim A (insert i s) = dim A s :=
  le_antisymm (not_lt.mp (mt detect_iff.mpr h)) (dim_mono _ (subset_insert _ _))

theorem dim_univ (A : Code I) : dim A univ = Rank A := by
  have h := short A univ
  rwa [cut_univ,show Rank (⊥ : Code I) = 0 from finrank_bot ℚ _,add_zero] at h

theorem extend_one (h : dim A s < dim A t) : ∃ i ∈ t, Detect A s i := by
  by_contra! no
  have sub : cut A s ≤ cut A t := fun x hx =>
    mem_cut.mpr ⟨cut_le _ _ hx,fun i hi => by_contra fun e => no _ hi ⟨x,hx,e⟩⟩
  have a := short A s
  have b := short A t
  have cmp := mono sub
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
