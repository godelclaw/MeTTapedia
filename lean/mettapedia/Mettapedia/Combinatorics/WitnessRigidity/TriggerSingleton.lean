import Mettapedia.Combinatorics.WitnessRigidity.TriggerDifference

/-!
# A forbidden singleton forces a global sign
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}

theorem blank_left (x : Pair I) : cross blank x = ∅ := by
  ext j
  simp [mem_cross,blank]

theorem blank_right (x : Pair I) : cross x blank = ∅ := by
  ext j
  simp [mem_cross,blank]

theorem singleton_eq (hi : i ∉ S) (hx : Sharp (insert i S) Γ X)
    (hn : ¬ Γ ∅) (hg : Γ {i}) (hu : Formed S Γ (cut S X i true)) :
    cut S X i true = cut S X i false := by
  have hh := hx.sections hi
  have he := (hh.cuts true).size.trans (hh.cuts false).size.symm
  have hz : (blank : Pair I) i = none := rfl
  rcases hh.nonzero (hu.blank_mem hn) with ha|ha
  · symm
    apply eq_of_subset_of_card_le _ he.le
    intro x h
    obtain ⟨hs,hx'|hx'⟩ := mem_cut.mp h
    · have h₁ := mem_cube.mp hs i hi
      exact (hx.safe _ ha _ hx' (by simp [cross_put h₁,blank_right])
        (by simpa [cross_put hz,blank_left])).elim
    exact mem_cut.mpr ⟨hs,.inr hx'⟩
  apply eq_of_subset_of_card_le _ he.symm.le
  intro x h
  obtain ⟨hs,hx'|hx'⟩ := mem_cut.mp h
  · have h₁ := mem_cube.mp hs i hi
    exact (hx.safe _ hx' _ ha (by simp [cross_put hz,blank_left])
      (by simpa [cross_put h₁,blank_right])).elim
  exact mem_cut.mpr ⟨hs,.inr hx'⟩

omit [Fintype I] in
theorem not_empty_edge (hn : ¬ Γ ∅) (he : Edge Γ E) : E.Nonempty :=
  nonempty_iff_ne_empty.mpr fun h => hn (h ▸ he.1)

omit [Fintype I] in
theorem opposite_disjoint (hc : Consistent S Γ σ) (he : E ⊆ S) (hf : F ⊆ S)
    (ha : shade Γ σ true E) (hd : shade Γ σ false F) : Disjoint E F :=
  disjoint_left.mpr fun i hi hj => Bool.false_ne_true
    (hd.2.symm.trans ((hc E he ha.1 F hf hd.1 i hi hj).symm.trans ha.2))

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
