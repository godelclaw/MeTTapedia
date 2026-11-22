import MettapediaFourColor.NativeFaceSideShore

/-!
# Exact joint degree accounting across complementary native face shores

Every original dart occurs on at least one shore. A dart occurs on both
precisely when its edge is on the literal cut. Counting these actual dart
sets gives the joint degree identity, including at boundary vertices and
parallel edge occurrences. No colouring or induction input is used.
-/
namespace FourColor.NativeFaceSideDegreeSum

open Equiv Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeFaceSideRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (side : OrbitFace R → Prop) (cut : Finset E)
  (separates : Cut R side cut)
  (leftRoot : Dart R side) (rightRoot : Dart R (fun f => ¬ side f))

def cutDegree (v : V) : ℕ := (Finset.univ.filter
  (fun d : R.D => R.vertOf d = v ∧ R.edgeOf d ∈ cut)).card

include separates in
theorem degree_sum (left : Vertex R side) (right : Vertex R (fun f => ¬ side f))
    (same : left.val = right.val) :
    degree (rotation R side leftRoot) left +
      degree (rotation R (fun f => ¬ side f) rightRoot) right =
        degree R left.val + cutDegree R cut left.val := by
  let original : Finset R.D := Finset.univ.filter (fun d => R.vertOf d = left.val)
  let first : Finset R.D := Finset.univ.filter
    (fun d => keep R side d ∧ R.vertOf d = left.val)
  let second : Finset R.D := Finset.univ.filter
    (fun d => keep R (fun f => ¬ side f) d ∧ R.vertOf d = left.val)
  let common : Finset R.D := Finset.univ.filter
    (fun d => R.vertOf d = left.val ∧ R.edgeOf d ∈ cut)
  have cover : first ∪ second = original := by
    ext d
    simp only [first,second,original,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,
      true_and,keep]
    by_cases a : side (dartOrbitFace R d) <;>
      by_cases b : side (dartOrbitFace R (R.alpha d)) <;> simp only [a,b] <;> tauto
  have shared : first ∩ second = common := by
    ext d
    simp only [first,second,common,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,
      true_and,keep,separates d]
    tauto
  have count := Finset.card_union_add_card_inter first second
  rw [cover,shared] at count
  rw [EulerianDartDeletion.degree_eq,EulerianDartDeletion.degree_eq,← same]
  exact count.symm

end
end FourColor.NativeFaceSideDegreeSum
