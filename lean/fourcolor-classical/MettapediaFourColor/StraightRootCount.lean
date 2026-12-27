import MettapediaFourColor.StraightRigid

/-!
# Counting components by growing the set reached from a list of roots
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Rigid

/-- Each component contains a listed vertex. The list may have repetitions. -/
def Roots (H : SimpleGraph V) (r : List V) :=
  ∀ v, ∃ t ∈ r, H.Reachable t v

theorem crossing {S : Set V} {r : List V} (cover : Roots H r)
    (start : ∀ t ∈ r, t ∈ S) {v} (out : v ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, H.Adj x y := by
  by_contra miss
  obtain ⟨t,a,h⟩ := cover v
  apply out
  rw [reachable_iff_reflTransGen] at h
  clear out
  induction h with
  | refl => exact start _ a
  | tail _ e ih => exact Classical.byContradiction fun n => miss ⟨_,ih,_,n,e⟩

theorem root_count [Finite V] {r : List V} (cover : Roots H r) :
    Nat.card V ≤ H.edgeSet.ncard + r.length := by
  let inside (S : Set V) := {e ∈ H.edgeSet | ∀ x ∈ e, x ∈ S}
  let rec grow (S : Set V) (start : ∀ t ∈ r, t ∈ S)
      (enough : S.ncard ≤ (inside S).ncard + r.length) :
      Nat.card V ≤ H.edgeSet.ncard + r.length := by
    by_cases full : ∀ v, v ∈ S
    · have h : S = Set.univ := Set.eq_univ_of_forall full
      have sub : inside S ⊆ H.edgeSet := fun _ e => e.1
      rw [h,Set.ncard_univ] at enough
      rw [← h] at enough
      exact enough.trans (Nat.add_le_add_right (Set.ncard_mono sub) _)
    obtain ⟨v,out⟩ := not_forall.mp full
    obtain ⟨x,a,y,b,h⟩ := crossing cover start out
    have le : insert s(x,y) (inside S) ⊆ inside (insert y S) := by
      rintro e (rfl|m)
      · refine ⟨h,?_⟩
        intro z hz
        rcases Sym2.mem_iff.mp hz with rfl|rfl <;> simp [a]
      exact ⟨m.1,fun i u => Or.inr (m.2 i u)⟩
    have fresh : s(x,y) ∉ inside S := fun m => b (m.2 y (by simp))
    have step := Set.ncard_mono le
    rw [Set.ncard_insert_of_notMem fresh] at step
    exact grow (insert y S) (fun t m => Or.inr (start t m))
      (by rw [Set.ncard_insert_of_notMem b]; omega)
    termination_by Nat.card V - S.ncard
    decreasing_by
      have e := Set.ncard_mono (Set.subset_univ (insert y S))
      rw [Set.ncard_univ,Set.ncard_insert_of_notMem b] at e
      rw [Set.ncard_insert_of_notMem b]
      omega
  classical
  exact grow (r.toFinset : Set V) (by simp) (by
    rw [Set.ncard_coe_finset]
    exact r.toFinset_card_le.trans (Nat.le_add_left _ _))

end Rigid

end
end FourColor.Augment.Local.Straight
