import Mettapedia.Combinatorics.WitnessRigidity.TriggerForced

/-!
# A maximum column contains both lifts or omits a prohibited direction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

def Cubical (S : Finset I) (F : Finset (Finset I)) (H : Finset I → Prop) :=
  ∃ R, Supports S H R ∧ F = R.powerset

def RigidOn (S : Finset I) :=
  ∀ F H, Antitone H → H ∅ → Optimal S F H → Cubical S F H

omit [Fintype I] in
theorem Cubical.empty (h : Cubical S F H) : ∅ ∈ F := by
  obtain ⟨_,_,rfl⟩ := h
  simp

theorem Optimal.nonempty (h : Optimal S F H) (h₀ : H ∅) : F.Nonempty := by
  have hh : 0 < best S H := card_pos.mpr
    ⟨blank,mem_filter.mpr ⟨blank_in _,by rwa [show active (blank : Pair I) = ∅ by
      ext; simp [mem_active,blank]]⟩⟩
  rw [← h.size] at hh
  obtain ⟨x,hx⟩ := card_pos.mp hh
  exact ⟨_,(mem_filter.mp hx).2.1⟩

theorem Exact.saturate (he : Exact S F H i) (hi : i ∉ S) (hh : Antitone H)
    (h₀ : H ∅) (ih : RigidOn S) :
    (back F i = ∅ ∧ ¬ H {i}) ∨ front F i = back F i := by
  have hl := ih _ _ hh h₀ he.low
  have hf := ih _ _ hh h₀ he.full
  have ha := hl.empty
  have hu (hb : ∅ ∈ back F i) : back F i ⊆ front F i := by
    obtain ⟨R,hr,hR⟩ := hl
    obtain ⟨T,ht,hT⟩ := hf
    have hs := he.clean.includes hi hh h₀ ha hb hR hT hr ht.1
    exact subset_union_right.trans
      (hT.subset.trans ((powerset_mono.mpr hs).trans hR.symm.subset))
  by_cases hp : H {i}
  · have hc := ih _ _ (next_anti hh i) hp he.common
    have hb := (mem_inter.mp hc.empty).2
    obtain ⟨R,hr,hR⟩ := hl
    obtain ⟨T,ht,hT⟩ := hc
    have hs := he.clean.shared hi hh hp ha hb hR hT hr.1 ht
    right
    exact Subset.antisymm (hR.subset.trans
      ((powerset_mono.mpr hs).trans (hT.symm.subset.trans inter_subset_right))) (hu hb)
  by_cases hb : (back F i).Nonempty
  · have hs := he.clean.blocked hi hh h₀ hp hb he.low.inside
    exact .inr (Subset.antisymm hs (hu (hs ha)))
  exact .inl ⟨not_nonempty_iff_eq_empty.mp hb,hp⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
