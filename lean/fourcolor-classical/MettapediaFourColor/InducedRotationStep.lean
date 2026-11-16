import MettapediaFourColor.PortBoundaryOrder

/-!
# Original rotation steps preserved by an induced shore

When the next original dart stays inside a shore, first return has one
step. Both its endpoints and its direction are retained literally.
-/
namespace FourColor.InducedRotationStep

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open InducedShoreRotation EdgeShoreFaceForkFold PermutationFirstReturnRestriction

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G) (side : Set V)

def ambient (d : (G.induce side).Dart) : G.Dart := ⟨(d.fst.val,d.snd.val),d.adj⟩

theorem ambient_injective : Function.Injective (ambient (G := G) side) := by
  intro d e same
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun d : G.Dart => d.fst) same)
  · exact Subtype.ext (congrArg (fun d : G.Dart => d.snd) same)

theorem rho_step (outer : LiteralDart data side) (d : (G.induce side).Dart)
    (inside : (data.toRotationSystem.rho (ambient side d)).snd ∈ side) :
    ambient side ((inducedData data side outer).toRotationSystem.rho d) =
      data.toRotationSystem.rho (ambient side d) := by
  let original := (dartEquiv data side).symm d
  have hit : InShore data.toRotationSystem.edgeOf (keep side)
      (data.toRotationSystem.rho original.val) := by
    apply (mem_keep_dart side _).mpr
    refine ⟨?_,inside⟩
    change data.toRotationSystem.vertOf (data.toRotationSystem.rho original.val) ∈ side
    rw [data.toRotationSystem.vert_rho]
    exact d.fst.property
  have step := nextHit_apply_of_step data.toRotationSystem.rho
    (InShore data.toRotationSystem.edgeOf (keep side)) original hit
  change ambient side ((dartEquiv data side).permCongr
    (literal data side outer).rho d) = _
  rw [Equiv.permCongr_apply]
  exact step

theorem phi_step (outer : LiteralDart data side) (d : (G.induce side).Dart)
    (inside : (data.toRotationSystem.rho (ambient side d.symm)).snd ∈ side) :
    ambient side ((inducedData data side outer).toRotationSystem.phi d) =
      data.toRotationSystem.rho (ambient side d.symm) := by
  exact rho_step data side outer d.symm inside

end
end FourColor.InducedRotationStep
