import MettapediaFourColor.NativeSmallEarTriangleContinuation
import MettapediaFourColor.OriginalWheelNativeDomain

/-!
# Every small-ear core triangle reconstructs the actual original source

The map is the native carrier of the original source's checked wheel
entry. Joint ear deletion and a geometric triangle split colour that
carrier; the original wheel reconstruction then restores a complete
colouring of the original graph. Both noncore seam degrees may be five
or six. Split occurrence and the strict native induction input remain
explicit; universal supply remains open.
-/
namespace FourColor.OriginalSmallEarTriangleContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere CliqueSeparatorColouring
open NativeThreeFringeSupply NativeJointEarSupply NativeTightEarInterface
open OriginalWheelFacialEntry

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X] [DecidableEq X]
  {G : SimpleGraph X} [DecidableRel G.Adj] (source : Data G)

local instance (entry : Entry source) : Finite entry.normal.Dart := entry.normal.finite
local instance (entry : Entry source) : Fintype entry.normal.Dart := Fintype.ofFinite _
local instance (entry : Entry source) : DecidableEq entry.normal.Dart := entry.normal.decEq
local instance (entry : Entry source) : Finite (plain source entry).normal.Dart :=
  entry.normal.finite
local instance (entry : Entry source) : Fintype (plain source entry).normal.Dart :=
  Fintype.ofFinite _
local instance (entry : Entry source) : DecidableEq (plain source entry).normal.Dart :=
  entry.normal.decEq

def core (entry : Entry source) (point : entry.normal.Dart) :=
  (rotation source entry).vertOf ((rotation source entry).alpha point)

variable (entry : Entry source) (point : entry.normal.Dart)
  (F : NativeEarBatch.Form (rotation source entry)
    (threes (rotation source entry) (core source entry point)))

local notation "R" => rotation source entry
local notation "c" => core source entry point
local notation "next" => NativeTightEarBatch.marker (rotation source entry) c F

theorem colourable (sphere : SphericalSixStarSupply.Sphere G source)
    (geometry : Geometry (rotation source entry))
    (degrees : ∀ v, v ≠ core source entry point →
      degree (rotation source entry) v = 3 ∨ degree (rotation source entry) v = 5 ∨
        degree (rotation source entry) v = 6)
    (remote : ∀ v, v ≠ core source entry point →
      ¬ (rotationPrimalGraph (rotation source entry)).Adj (core source entry point) v →
        5 ≤ degree (rotation source entry) v)
    (isolated : ∀ v, v ≠ core source entry point → degree (rotation source entry) v = 3 →
      ∀ w, w ≠ core source entry point → (rotationPrimalGraph (rotation source entry)).Adj v w →
        degree (rotation source entry) w = 6)
    (noShared : ¬ Shared (rotation source entry) (core source entry point))
    (simple : NativeSimpleCore.Simple (rotation source entry))
    (old : degree (rotation source entry) (core source entry point) =
      2 * (threes (rotation source entry) (core source entry point)).card + 6)
    (few : (threes (rotation source entry) (core source entry point)).card ≤ 4)
    {left right : Finset F.Vertex}
    (split : Split (rotationPrimalGraph F.map) Finset.univ left right)
    (a b : F.Vertex) (shared : left ∩ right = {next,a,b})
    (notA : next ≠ a) (notB : next ≠ b) (different : a ≠ b)
    (smaller : NativeTwoSeamContinuation.Smaller (rotation source entry)) : G.Colorable 4 := by
  have parent := NativeSmallEarTriangleContinuation.colourable (R) c geometry degrees remote
    isolated noShared F simple old few split a b shared notA notB different smaller
  obtain ⟨full,_⟩ := OriginalWheelNativeDomain.reconstruct source sphere entry parent.some
  exact ⟨full⟩

end
end FourColor.OriginalSmallEarTriangleContinuation
