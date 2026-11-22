import MettapediaFourColor.NativeFaceSideShore

/-!
# A missing shore vertex pays for both orientations of its incident edges

The retained facial shore omits every dart based at an excluded vertex
and every reverse dart. Looplessness makes the two collections disjoint.
The resulting exact lower bound leaves room for a boundary diagonal,
without comparing artificial encodings or abstract graph sizes.
-/
namespace FourColor.NativeShoreDartBudget

open Equiv Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (boundary : Finset V) (side : OrbitFace R → Prop)
  (root : NativeFaceSideRotation.Dart R side)

theorem omitted_vertex (v : V) (absent : v ∉ NativeFaceShores.left R boundary side) :
    Nat.card (NativeFaceSideRotation.rotation R side root).D + 2 * degree R v ≤
      Nat.card R.D := by
  let kept : Finset R.D := Finset.univ.filter (NativeFaceSideRotation.keep R side)
  let outgoing := R.dartsAt v
  let incoming := outgoing.image R.alpha
  have based (d : R.D) (member : d ∈ outgoing) : R.vertOf d = v :=
    (Finset.mem_filter.mp member).2
  have rejected (d : R.D) (member : d ∈ outgoing) :
      ¬ NativeFaceSideRotation.keep R side d := by
    intro accepted
    have inside := NativeFaceSideShore.source_member R boundary side d accepted
    exact absent (based d member ▸ inside)
  have two : Disjoint outgoing incoming := by
    apply Finset.disjoint_left.mpr
    intro d first second
    obtain ⟨e,he,same⟩ := Finset.mem_image.mp second
    have target : R.vertOf (R.alpha e) = v := same.symm ▸ based d first
    exact R.no_self_loops e ((based e he).trans target.symm)
  have missing : Disjoint kept (outgoing ∪ incoming) := by
    apply Finset.disjoint_left.mpr
    intro d accepted gone
    have retained := (Finset.mem_filter.mp accepted).2
    rcases Finset.mem_union.mp gone with first | second
    · exact rejected d first retained
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp second
      apply rejected e he
      have back := NativeFaceSideRotation.closed R side (R.alpha e) retained
      simpa only [R.alpha_involutive] using back
  have bound := Finset.card_le_card (Finset.subset_univ (s := kept ∪ (outgoing ∪ incoming)))
  rw [Finset.card_union_of_disjoint missing,Finset.card_union_of_disjoint two,
    Finset.card_univ] at bound
  have reversed : incoming.card = outgoing.card :=
    Finset.card_image_of_injective outgoing R.alpha.injective
  have count : Nat.card (NativeFaceSideRotation.rotation R side root).D = kept.card := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card {d : R.D // NativeFaceSideRotation.keep R side d} = kept.card
    rw [Fintype.card_subtype]
  rw [← count,reversed] at bound
  change Nat.card (NativeFaceSideRotation.rotation R side root).D +
    (degree R v + degree R v) ≤ Fintype.card R.D at bound
  simpa only [Nat.card_eq_fintype_card,two_mul] using bound

end
end FourColor.NativeShoreDartBudget
