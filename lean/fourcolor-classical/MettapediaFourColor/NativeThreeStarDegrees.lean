import MettapediaFourColor.NativeThreeStarGeometry

/-!
# Exact native degree loss at a deleted three-star

Each actual neighbour loses one dart incidence. Other retained vertices
lose none. Three-valence and facial geometry make the three neighbours
distinct, so this law remains valid in an ambient multigraph.
-/
namespace FourColor.NativeThreeStar

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)

local notation "S" => reduced R d geometry three
include geometry three

theorem removed_at (v : V) (away : v ≠ R.vertOf d) :
    ((removed R d).filter fun x => R.vertOf x = v).card =
      if (rotationPrimalGraph R).Adj (R.vertOf d) v then 1 else 0 := by
  by_cases near : (rotationPrimalGraph R).Adj (R.vertOf d) v
  · have adjacency := near
    obtain ⟨x,source,target⟩ := near
    obtain ⟨i,same⟩ := hub_dart R d geometry three x source
    have value : neighbour R d i = v :=
      (congrArg (fun x => R.vertOf (R.alpha x)) same).trans target
    have erased : (removed R d).filter (fun x => R.vertOf x = v) = {reverse R d i} := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨member,source⟩
        rw [removed_spokes R d geometry three] at member
        rcases Finset.mem_union.mp member with forward | backward
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp forward
          rw [spoke_source R d] at source
          exact False.elim (away source.symm)
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp backward
          have equal : j = i := neighbour_injective R d geometry three (source.trans value.symm)
          rw [equal]
      · rintro rfl
        refine ⟨?_,value⟩
        rw [removed_spokes R d geometry three]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [erased,Finset.card_singleton,ite_eq_left adjacency]
  · rw [ite_eq_right near]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x member
    obtain ⟨missing,source⟩ := Finset.mem_filter.mp member
    have notKeep := (Finset.mem_filter.mp missing).2
    have target : R.vertOf (R.alpha x) = R.vertOf d := by
      by_contra absent
      exact notKeep ⟨source ▸ away,absent⟩
    exact near ⟨R.alpha x,target,by simpa only [R.alpha_involutive] using source⟩

theorem degree_loss (v : EulerianDartDeletion.Vertex R (keep R d)) :
    degree S v + (if (rotationPrimalGraph R).Adj (R.vertOf d) v.val then 1 else 0) =
      degree R v.val := by
  have balance := degree_balance R d geometry three v
  rw [removed_at R d geometry three v.val
    ((retained_vertex_iff R d geometry three v.val).mp v.property)] at balance
  exact balance

theorem neighbour_degree (i : Fin 3) :
    degree S (project R d geometry three (neighbour R d i)) + 1 =
      degree R (neighbour R d i) := by
  have near : (rotationPrimalGraph R).Adj (R.vertOf d) (neighbour R d i) :=
    ⟨spoke R d i,spoke_source R d i,rfl⟩
  have balance := degree_loss R d geometry three (project R d geometry three (neighbour R d i))
  rw [project_value R d geometry three _ (neighbour_away R d i),ite_eq_left near] at balance
  exact balance

end
end FourColor.NativeThreeStar
