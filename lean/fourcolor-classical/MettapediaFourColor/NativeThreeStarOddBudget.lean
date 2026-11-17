import MettapediaFourColor.NativeCoreThreeStar
import MettapediaFourColor.NativeCoreParity

/-!
# The maximal odd-budget cost of one native three-star

The deleted odd vertex pays for one newly odd neighbour. At most the
other neighbour remains unpaid. Thus an arbitrary three-deletion at the
core increases the total odd noncore count by at most one.
-/
namespace FourColor.NativeThreeStarOddBudget

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)

local notation "S" => reduced R d geometry three
local notation "c" => neighbour R d 0
local notation "C" => project R d geometry three c

theorem unpaid_budget : (NativeCoreParity.oddOutside S C).card ≤
    (NativeCoreParity.oddOutside R c).card + 1 := by
  let extra := project R d geometry three (neighbour R d 1)
  let move (v : EulerianDartDeletion.Vertex R (keep R d)) : V :=
    if v.val = neighbour R d 2 then R.vertOf d else v.val
  have count : ((NativeCoreParity.oddOutside S C).erase extra).card ≤
      (NativeCoreParity.oddOutside R c).card := by
    apply Finset.card_le_card_of_injOn move
    · intro v member
      obtain ⟨notExtra,member⟩ := Finset.mem_erase.mp member
      obtain ⟨away,newOdd⟩ := (Finset.mem_filter.mp member).2
      have oldAway := NativeCoreThreeStar.original_away R d geometry three v away
      by_cases atOther : v.val = neighbour R d 2
      · simp only [move,ite_eq_left atOther]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(neighbour_away R d 0).symm,
          by rw [three]; decide⟩
      · simp only [move,ite_eq_right atOther]
        have notFirst : v.val ≠ neighbour R d 1 := by
          intro same
          apply notExtra
          exact Subtype.ext (same.trans
            (project_value R d geometry three _ (neighbour_away R d 1)).symm)
        have notNear : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) v.val := by
          rintro ⟨x,source,target⟩
          obtain ⟨i,same⟩ := hub_dart R d geometry three x source
          have value : neighbour R d i = v.val :=
            (congrArg (fun x => R.vertOf (R.alpha x)) same).trans target
          fin_cases i
          · exact oldAway value.symm
          · exact notFirst value.symm
          · exact atOther value.symm
        have balance := degree_loss R d geometry three v
        rw [ite_eq_right notNear,Nat.add_zero] at balance
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,oldAway,balance ▸ newOdd⟩
    · intro a _ b _ same
      have aAway := (retained_vertex_iff R d geometry three a.val).mp a.property
      have bAway := (retained_vertex_iff R d geometry three b.val).mp b.property
      by_cases ha : a.val = neighbour R d 2
      · by_cases hb : b.val = neighbour R d 2
        · exact Subtype.ext (ha.trans hb.symm)
        · simp only [move,ite_eq_left ha,ite_eq_right hb] at same
          exact False.elim (bAway same.symm)
      · by_cases hb : b.val = neighbour R d 2
        · simp only [move,ite_eq_right ha,ite_eq_left hb] at same
          exact False.elim (aAway same)
        · simp only [move,ite_eq_right ha,ite_eq_right hb] at same
          exact Subtype.ext same
  by_cases member : extra ∈ NativeCoreParity.oddOutside S C
  · have erased := Finset.card_erase_add_one member
    omega
  · rw [Finset.erase_eq_of_notMem member] at count
    omega

end
end FourColor.NativeThreeStarOddBudget
