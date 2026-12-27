import MettapediaFourColor.LocalPortHaloConstruction

/-!
# Strict gain on native narrow states

The construction produces a complete dual colouring. Both
coordinate changes are determined by this one field.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}


open Junction.Opposite


include sphere g in
theorem field (hit : Construct (LowFaces.dualGraph D)) :
    ∃ w, Phase.Sound G w ∧ ∀ k, Boundary G k 0 →
      Phase.Layer G stepBit k (combine k w) ∧ Phase.Layer G unitBit (combine k w) w :=
  Islands.Sides.sound sphere g hit.colour

include sphere g in
theorem gain (a : Narrow G r W) (hit : Construct (LowFaces.dualGraph D)) :
    ∃ q, Better G r q := by
  obtain ⟨_,w,_⟩ := field sphere g hit
  exact sound_gain g a w

include sphere g in
theorem chain_gain (a : Narrow G r W) {n k : ℕ}
    (read : LowFaces.dualGraph D →g chain (FiniteAntiprism.cycle n) k) :
    ∃ q, Better G r q :=
  gain sphere g a (.tube read)
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
