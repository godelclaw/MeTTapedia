import MettapediaFourColor.LocalPortSideHall

/-!
# Pruning an assignment of the first palette

Keep a corner if each other triangle has some compatible answer.
Iterate until the lists stop shrinking. A pass never deletes a
joint answer. Conversely the stable lists have a joint answer if
none is empty.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
open SimpleGraph Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} [Fintype U] {H : SimpleGraph U}
  {x y z : U}

variable {C : Tile H → Finset U}

def prune (C : Tile H → Finset U) (s : Tile H) : Finset U :=
  (C s).filter fun x => ∀ t, s ≠ t → ∃ y ∈ C t, ¬ H.Adj x y

theorem subset (s : Tile H) : prune C s ⊆ C s := filter_subset _ _

theorem retained {f : Tile H → U} : Choice (prune C) f ↔ Choice C f := by
  constructor
  · exact fun h => ⟨fun s => subset s (h.1 s),h.2⟩
  exact fun h => ⟨fun s => mem_filter.mpr
    ⟨h.1 s,fun t ne => ⟨f t,h.1 t,h.2 s t ne⟩⟩,h.2⟩

def weight (C : Tile H → Finset U) := ∑ s, (C s).card

theorem drop (ne : prune C ≠ C) : weight (prune C) < weight C := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact sum_lt_sum (fun s _ => card_le_card (subset s))
    ⟨i,mem_univ _,card_lt_card ⟨subset i,fun h => hi (Subset.antisymm (subset i) h)⟩⟩

theorem stable (C : Tile H → Finset U) :
    ∃ n ≤ weight C, prune (prune^[n] C) = prune^[n] C := by
  by_cases eq : prune C = C
  · exact ⟨0,Nat.zero_le _,eq⟩
  have lt := drop eq
  obtain ⟨n,le,h⟩ := stable (prune C)
  exact ⟨n+1,by omega,by simpa only [Function.iterate_succ_apply] using h⟩
termination_by weight C

theorem decision (sp : Sparse H) (fit : Fits C) {n : ℕ}
    (stop : prune (prune^[n] C) = prune^[n] C) :
    (∃ f, Choice C f) ↔ ∀ s, (prune^[n] C s).Nonempty := by
  have keep (m : ℕ) (f : Tile H → U) : Choice (prune^[m] C) f ↔ Choice C f := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',retained,ih]
  constructor
  · rintro ⟨f,h⟩ s
    exact ⟨_,((keep n f).mpr h).1 s⟩
  intro full
  have sub (m : ℕ) : Fits (prune^[m] C) := by
    induction m with
    | zero => exact fit
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact fun s => (subset s).trans (ih s)
  have ok : Supported (prune^[n] C) := by
    refine ⟨full,fun s t ne x hx => ?_⟩
    have mem : x ∈ prune (prune^[n] C) s := by rwa [stop]
    exact (mem_filter.mp mem).2 t ne
  obtain ⟨f,h⟩ := choose_joint sp (sub n) ok
  exact ⟨f,(keep n f).mp h⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Corners
