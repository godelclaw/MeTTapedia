import MettapediaFourColor.HexLayerWeight
import MettapediaFourColor.HexLayerExclude

/-!
# Forty degrees on any deep hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexLayer
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence
open ReferenceEvenWheelExclusion (original native dualGraph dart_count)
open MinimalExceptionalEmbedding (rotation)
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

variable {S T : Set (OrbitFace (original A small pt).toRotationSystem)}
  {X Y : Fin 6 → OrbitFace (original A small pt).toRotationSystem}

open HexEar RingCut

variable (s : Fence (dualGraph A small pt) S T X) (a : 4 ≤ S.ncard) (b : 4 ≤ T.ncard)
include s a b

theorem seven_inside (i : Fin 6) :
    7 ≤ width (dualGraph A small pt) S (X i) +
      width (dualGraph A small pt) S (X (i + 1)) +
      width (dualGraph A small pt) S (X (i + 2)) := by
  have u := weight (z := turn i X)
    (fun j => wide_of_large A small pt s a (by omega) (i + j)) (no_three A small pt s a b i)
  simpa [turn] using u

theorem six (i : Fin 6) : 6 ≤ (dualGraph A small pt).degree (X i) := by
  rw [degree s]
  have u := wide_two (wide_of_large A small pt s a (by omega) i)
  have v := wide_two (wide_of_large A small pt s.symm b (by omega) i)
  omega

theorem twenty (i : Fin 6) :
    20 ≤ (dualGraph A small pt).degree (X i) +
      (dualGraph A small pt).degree (X (i + 1)) +
      (dualGraph A small pt).degree (X (i + 2)) := by
  rw [degree s,degree s,degree s]
  have u := seven_inside A small pt s a b i
  have v := seven_inside A small pt s.symm b a i
  omega

theorem forty :
    40 ≤ ∑ i, (dualGraph A small pt).degree (X i) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_one]
  let d i := (dualGraph A small pt).degree (X i)
  have u : 20 ≤ d 0 + d 1 + d 2 := twenty A small pt s a b 0
  have v : 20 ≤ d 3 + d 4 + d 5 := twenty A small pt s a b 3
  change 40 ≤ d 0 + (d 1 + (d 2 + (d 3 + (d 4 + d 5))))
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.HexLayer
