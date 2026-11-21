import MettapediaFourColor.NativeEightOddColouring
import MettapediaFourColor.NativeParallelCapResource

/-!
# Balanced actual parallel caps reconstruct a whole native colouring

Each actual cap with at most eight odd noncore vertices has a complete
colouring from the closed induction. The two fields align on the actual
two-vertex clique and reconstruct the entire input. In the twelve-odd
domain, the joint cap budget is at most fourteen, so six odd vertices on
each cap already suffice. No smaller-colouring hypothesis is assumed.
-/
namespace FourColor.NativeBalancedEightCaps
open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeParallelCutSides NativeParallelCapGeometry
open NativeParallelCapTriangles ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (a b : R.D)
  (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)
  (F : NativeParallelCapGeometry.Form R a b side separates)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
variable (outer : F.Dart)
local notation "S" => NativeTriangularRealization.rotation F.toForm outer
local notation "c" => core R a b geometry side separates F

include source target geometry separates different in
theorem raw_colour
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (bounded : (NativeCoreParity.oddOutside S c).card ≤ 8) :
    (rotationPrimalGraph (NativeParallelCapGeometry.raw R a b side separates)).Colorable 4 := by
  have frame := NativeParallelCapResource.frame R a b source target geometry side separates
    different F outer upper remote odd
  have colour := NativeEightOdd.colourable S c
    (NativeTriangularRealization.geometry F.toForm outer) frame.1 frame.2.1 bounded
  obtain ⟨whole,_⟩ := NativeRotationFacialNormalization.reconstruct
    (NativeParallelCapGeometry.raw R a b side separates) F
    (NativeParallelCapGeometry.cyclic R a b geometry side separates) outer colour.some
  exact ⟨whole⟩

def shore_colour
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (bounded : (NativeCoreParity.oddOutside S c).card ≤ 8) :
    CliqueSeparatorColouring.ColouringOn (rotationPrimalGraph R)
      (NativeFaceShores.left R (boundary R a) side) (Fin 4) := by
  let iso := NativeParallelCapGeometry.graphIso R a b source target geometry side separates
  let colour := (raw_colour R a b source target geometry side separates different F outer
    upper remote odd bounded).some
  exact SimpleGraph.Coloring.mk (fun v => colour (iso.symm v))
    (fun edge => colour.valid (iso.symm.map_rel_iff.mpr edge))

variable (N : NativeParallelCapGeometry.Form R a b (fun f => ¬ side f)
  (NativeParallelCapFrame.complement_cut R a b side separates))
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq
variable (other : N.Dart)
local notation "reverse" => NativeParallelCapFrame.complement_cut R a b side separates
local notation "T" => NativeTriangularRealization.rotation N.toForm other
local notation "k" => core R a b geometry (fun f => ¬ side f) reverse N

include source target geometry separates different in
theorem supplied
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (left : (NativeCoreParity.oddOutside S c).card ≤ 8)
    (right : (NativeCoreParity.oddOutside T k).card ≤ 8) :
    (rotationPrimalGraph R).Colorable 4 := by
  let first := shore_colour R a b source target geometry side separates different F outer
    upper remote odd left
  let second := shore_colour R a b source target geometry (fun f => ¬ side f) reverse
    different N other upper remote odd right
  have rightEq : NativeFaceShores.left R (boundary R a) (fun f => ¬ side f) =
      NativeFaceShores.right R (boundary R a) side := by
    ext v
    simp only [NativeFaceShores.left,NativeFaceShores.right]
  let last : CliqueSeparatorColouring.ColouringOn (rotationPrimalGraph R)
      (NativeFaceShores.right R (boundary R a) side) (Fin 4) := rightEq ▸ second
  obtain ⟨_,whole,_,_⟩ := CliqueSeparatorColouring.reconstruct (rotationPrimalGraph R)
    (shore_split R a b source target geometry side separates) first last
  exact ⟨SimpleGraph.Coloring.mk (fun v => whole ⟨v,Finset.mem_univ _⟩)
    (fun edge => whole.valid edge)⟩

include source target geometry separates different in
theorem of_six_each
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (left : 6 ≤ (NativeCoreParity.oddOutside S c).card)
    (right : 6 ≤ (NativeCoreParity.oddOutside T k).card) :
    (rotationPrimalGraph R).Colorable 4 := by
  have joint := NativeParallelCapResource.joint_upper R a b source target geometry side separates
    different F outer N other
  exact supplied R a b source target geometry side separates different F outer N other
    upper remote odd (by omega) (by omega)

end
end FourColor.NativeBalancedEightCaps
