import MettapediaFourColor.FivePortCycleTangle
import Mettapedia.GraphTheory.FourColor.GeneralSlabEmbedding

/-!
# The joint cycle constructor as a two-sided physical layer

The input ports are the five inward positions and the output ports are
the five old cut positions. Vertices, cycle edges and port colours are
unchanged. The local rotation only orders the three existing incidences;
the ambient slab interpretation uses their literal endpoints and mates.
-/
namespace FourColor.FivePortOpenLayer

open Mettapedia.GraphTheory.FourColor
open GoertzelV24OpenTangleComposition
open FivePortLayerWitness (NativeColour Proper port position)

noncomputable section

def cycleRotation : Equiv.Perm FivePortCycleTangle.Dart :=
  FivePortCycleTangle.incidence.trans
    ((Equiv.prodCongr (Equiv.refl (Fin 10)) (finRotate 3)).trans
      FivePortCycleTangle.incidence.symm)

theorem rotation_vertex : ∀ d,
    FivePortCycleTangle.tangle.vert (cycleRotation d) =
      FivePortCycleTangle.tangle.vert d := by decide +kernel

def edgePairing : Equiv.Perm FivePortCycleTangle.Interior where
  toFun := FivePortCycleTangle.tangle.alpha
  invFun := FivePortCycleTangle.tangle.alpha
  left_inv := FivePortCycleTangle.tangle.alpha_involutive
  right_inv := FivePortCycleTangle.tangle.alpha_involutive

variable (mask : Fin 1024) (five : FivePortLayerCode.count mask.val = 5)

def portOrder : (Fin 5 ⊕ Fin 5) ≃ Fin 10 :=
  (Equiv.sumComm (Fin 5) (Fin 5)).trans (FivePortCycleTangle.orderedPorts mask five)

def dartOrder : (FivePortCycleTangle.Interior ⊕ (Fin 5 ⊕ Fin 5)) ≃
    FivePortCycleTangle.Dart := Equiv.sumCongr (Equiv.refl _) (portOrder mask five)

def vertexOf (d : FivePortCycleTangle.Interior ⊕ (Fin 5 ⊕ Fin 5)) : Fin 10 :=
  FivePortCycleTangle.tangle.vert (dartOrder mask five d)

theorem vertex_fields : twoSidedOpenTangleVertOf
      (fun d => FivePortCycleTangle.tangle.vert (.inl d))
      (position mask.val false) (position mask.val true) = vertexOf mask five := by
  funext d
  rcases d with d | (i | i) <;> rfl

def tangle : TwoSidedOpenTangleData (Fin 10) FivePortCycleTangle.Interior (Fin 5) (Fin 5) where
  interiorVert := fun d => FivePortCycleTangle.tangle.vert (.inl d)
  leftVert := position mask.val false
  rightVert := position mask.val true
  interiorAlpha := edgePairing
  interiorAlpha_involutive := FivePortCycleTangle.tangle.alpha_involutive
  interiorAlpha_fixfree := FivePortCycleTangle.tangle.alpha_fixfree
  rho := (dartOrder mask five).trans (cycleRotation.trans (dartOrder mask five).symm)
  vert_rho := by
    intro d
    rw [vertex_fields]
    simp only [vertexOf,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact rotation_vertex (dartOrder mask five d)
  interior_no_self_loops := FivePortCycleTangle.tangle.no_self_loops
  outer := .inr (.inr 0)

theorem actual_vertex (d : FivePortCycleTangle.Interior ⊕ (Fin 5 ⊕ Fin 5)) :
    (tangle mask five).vertOf d = vertexOf mask five d := by
  rcases d with d | (i | i) <;> rfl

def field (colouring : Fin 10 → NativeColour) : (tangle mask five).Coloring :=
  (FivePortCycleTangle.colouring colouring).color ∘ dartOrder mask five

theorem proper (colouring : Fin 10 → NativeColour) (valid : Proper colouring) :
    (tangle mask five).IsTaitColoring (field mask five colouring) := by
  have physical := FivePortCycleTangle.proper colouring valid
  refine ⟨fun d => (FivePortCycleTangle.colouring colouring).invariant d,?_,fun d => physical.1 _⟩
  intro d e same different
  apply physical.2 _ _
  · simpa only [actual_vertex,vertexOf] using same
  · exact (dartOrder mask five).injective.ne different

theorem inward_word (colouring : Fin 10 → NativeColour) (i : Fin 5) :
    field mask five colouring (.inr (.inl i)) = port colouring (position mask.val false i) := rfl

theorem outward_word (colouring : Fin 10 → NativeColour) (i : Fin 5) :
    field mask five colouring (.inr (.inr i)) = port colouring (position mask.val true i) := rfl

end
end FourColor.FivePortOpenLayer
