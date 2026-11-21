import MettapediaFourColor.NativeSevenOddColouring

/-!
# One side of every twelve-odd parallel cut is independently colourable

The two cap interiors share the source odd resource. At most two extra
odd slots occur at the two seam tips. The joint total is therefore at
most fourteen, so the closed seven-odd theorem colours at least one cap.
The other cap still requires a continuation; balance is not assumed.
-/
namespace FourColor.NativeParallelCapResource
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
local notation "h" => tip R a b geometry side separates F

include source target different in
theorem frame
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12) :
    (∀ v, v ≠ c → degree S v ≤ 6) ∧
    (∀ v, v ≠ c → ¬ (rotationPrimalGraph S).Adj c v → 5 ≤ degree S v) ∧
    (NativeCoreParity.oddOutside S c).card ≤ 12 ∧
    ∃ v, (rotationPrimalGraph S).Adj c v ∧ degree S v ≤ 4 := by
  let opposite : OrbitFace R → Prop := fun f => ¬ side f
  have reverse := NativeParallelCapFrame.complement_cut R a b side separates
  obtain ⟨N⟩ := NativeParallelCapGeometry.form R a b source target geometry opposite reverse
    different
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  let raw := NativeParallelCapGeometry.raw R a b opposite reverse
  obtain ⟨point, _⟩ := N.onto
    (raw.vertOf (NativeParallelCapGeometry.outer R a b opposite reverse))
  exact NativeParallelJointOdd.frame R a b source target geometry side separates different F outer
    N point upper remote odd

variable (N : NativeParallelCapGeometry.Form R a b (fun f => ¬ side f)
  (NativeParallelCapFrame.complement_cut R a b side separates))
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq
variable (other : N.Dart)
local notation "reverse" => NativeParallelCapFrame.complement_cut R a b side separates
local notation "T" => NativeTriangularRealization.rotation N.toForm other
local notation "k" => core R a b geometry (fun f => ¬ side f) reverse N
local notation "j" => tip R a b geometry (fun f => ¬ side f) reverse N

include source target different in
theorem joint_upper :
    (NativeCoreParity.oddOutside S c).card + (NativeCoreParity.oddOutside T k).card ≤
      (NativeCoreParity.oddOutside R (R.vertOf a)).card + 2 := by
  have joint := NativeParallelJointOdd.joint_interior R a b source target geometry side separates
    different F outer N other
  have left := ParallelCapOddBudget.count S c h
    (NativeParallelCapFrame.seam_edge R a b source target geometry side separates F outer)
  have right := ParallelCapOddBudget.count T k j
    (NativeParallelCapFrame.seam_edge R a b source target geometry (fun f => ¬ side f)
      reverse N other)
  split_ifs at left right joint <;> omega

include source target different in
theorem one_seven (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12) :
    (NativeCoreParity.oddOutside S c).card ≤ 7 ∨
      (NativeCoreParity.oddOutside T k).card ≤ 7 := by
  have total := joint_upper R a b source target geometry side separates different F outer N other
  omega

include source target geometry different in
theorem one_colourable
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12) :
    (rotationPrimalGraph S).Colorable 4 ∨ (rotationPrimalGraph T).Colorable 4 := by
  rcases one_seven R a b source target geometry side separates different F outer N other odd with
    left | right
  · have resource := frame R a b source target geometry side separates different F outer
      upper remote odd
    exact Or.inl (NativeSevenOdd.colourable S c
      (NativeTriangularRealization.geometry F.toForm outer) resource.1 resource.2.1 left)
  · have resource := frame R a b source target geometry (fun f => ¬ side f) reverse different
      N other upper remote odd
    exact Or.inr (NativeSevenOdd.colourable T k
      (NativeTriangularRealization.geometry N.toForm other) resource.1 resource.2.1 right)

end
end FourColor.NativeParallelCapResource
