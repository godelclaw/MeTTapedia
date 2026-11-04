import MettapediaFourColor.AntiprismSites
import MettapediaFourColor.AntiprismAdjacency

/-!
# Alternating geometric supply on an even capped antiprism

Choose alternating vertices on the top ring and fan towards the preceding
bottom vertex. Each remaining ring vertex receives exactly one parity
flip. The poles receive none. This supplies the joint cancellation law
without choosing any colouring of the sphere.
-/

namespace FourColor.AntiprismDarts

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere FanHoleSite FanHoleBatch
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] (c : Equiv.Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i) (rim : ∀ i j, c.SameCycle i j)
  (noTwo : ∀ i, c (c i) ≠ i) (mark : I → Bool)

abbrev Selected := {i : I // mark i = false}

def alternatingSites (i : Selected mark) : Site (system c root noFixed) :=
  topBackward c root noFixed rim noTwo i.val

theorem sum_selected_hit (i : I) :
    (∑ j : Selected mark, if j.val = i then 1 else 0) =
      if mark i = false then (1 : ℕ) else 0 := by
  by_cases chosen : mark i = false
  · rw [if_pos chosen,Finset.sum_eq_single (⟨i,chosen⟩ : Selected mark)]
    · simp
    · intro j _ different
      have ne : j.val ≠ i := fun eq => different (Subtype.ext eq)
      simp [ne]
    · simp
  · rw [if_neg chosen]
    apply Finset.sum_eq_zero
    intro j _
    have ne : j.val ≠ i := fun eq => chosen (eq ▸ j.property)
    simp [ne]

theorem alternating_independent (alternating : ∀ i, mark (c i) = !mark i) :
    Independent (system c root noFixed) (alternatingSites c root noFixed rim noTwo mark) := by
  intro i j different
  constructor
  · rw [alternatingSites,alternatingSites,topBackward_hub,topBackward_hub]
    intro same
    exact different (Subtype.ext (Prod.mk.inj (Sum.inl.inj same)).2)
  · rw [alternatingSites,alternatingSites,topBackward_hub,topBackward_hub,top_adj]
    rintro (same | same)
    · have impossible := alternating i.val
      rw [same,j.property,i.property] at impossible
      contradiction
    · have impossible := alternating j.val
      rw [same,i.property,j.property] at impossible
      contradiction

theorem alternating_top_sum (i : I) :
    (∑ j : Selected mark,
      (alternatingSites c root noFixed rim noTwo mark j).contribution (.inl (false,i))) =
      if mark (c i) = false then 1 else 0 := by
  simp only [alternatingSites,topBackward_contribution,Sum.inl.injEq,Prod.mk.injEq,
    Bool.false_eq_true,Bool.true_eq_false,and_false,false_and,true_and,ite_false,
    Nat.add_zero]
  simpa only [Equiv.symm_apply_eq] using sum_selected_hit mark (c i)

theorem alternating_bottom_sum (i : I) :
    (∑ j : Selected mark,
      (alternatingSites c root noFixed rim noTwo mark j).contribution (.inl (true,i))) =
      (if mark i = false then 1 else 0) + (if mark (c i) = false then 1 else 0) := by
  simp only [alternatingSites,topBackward_contribution,Sum.inl.injEq,Prod.mk.injEq,
    Bool.false_eq_true,Bool.true_eq_false,and_false,false_and,true_and,ite_false,
    Nat.zero_add,Equiv.symm_apply_eq,Finset.sum_add_distrib,sum_selected_hit]

theorem alternating_pole_sum (pole : Bool) :
    (∑ j : Selected mark,
      (alternatingSites c root noFixed rim noTwo mark j).contribution (.inr pole)) = 0 := by
  simp [alternatingSites,topBackward_contribution]

theorem alternating_cancel (alternating : ∀ i, mark (c i) = !mark i)
    (even : Even (Fintype.card I)) :
    Cancel (alternatingSites c root noFixed rim noTwo mark) := by
  intro v kept
  rcases v with ⟨side,i⟩ | pole
  · cases side
    · have unchosen : mark i = true := by
        cases hi : mark i with
        | false =>
          exfalso
          apply kept ⟨i,hi⟩
          exact (topBackward_hub c root noFixed rim noTwo i).symm
        | true => rfl
      rw [degree_top,alternating_top_sum,alternating,unchosen]
      decide
    · rw [degree_bottom,alternating_bottom_sum,alternating]
      cases mark i <;> decide
  · rw [alternating_pole_sum,Nat.add_zero]
    cases pole
    · rw [degree_north]
      exact Nat.even_iff.mp even
    · rw [degree_south]
      exact Nat.even_iff.mp even

theorem alternating_output (alternating : ∀ i, mark (c i) = !mark i)
    (even : Even (Fintype.card I)) :
    Nonempty (Output (system c root noFixed) (alternatingSites c root noFixed rim noTwo mark)) :=
  output_exists _ _ (geometry c root noFixed rim)
    (alternating_independent c root noFixed rim noTwo mark alternating)
    (alternating_cancel c root noFixed rim noTwo mark alternating even)

include rim noTwo in
theorem alternating_four_colourable (alternating : ∀ i, mark (c i) = !mark i)
    (even : Even (Fintype.card I)) :
    (rotationPrimalGraph (system c root noFixed)).Colorable 4 :=
  FanHoleBatch.four_colourable _ (geometry c root noFixed rim) _
    (alternating_independent c root noFixed rim noTwo mark alternating)
    (alternating_cancel c root noFixed rim noTwo mark alternating even)

end
end FourColor.AntiprismDarts
