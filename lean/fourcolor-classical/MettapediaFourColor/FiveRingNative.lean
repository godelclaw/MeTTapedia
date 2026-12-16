import MettapediaFourColor.FiveRingCapped
import MettapediaFourColor.NativeBandSourceFold

/-!
# Strict fixed-registration reduction from actual pentagonal cells

The cell theorem extracts both disks and accounts for every source
edge. With at least four interior rows we discard all of them, including
an odd number, keeping the indexing at both ends unchanged.
-/
namespace FourColor.FiveRingReturn
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap CylinderDarts BandStarGeometry
open NativeBandCells.Cells GoertzelV24FaceDualConnectedness
open NativeBandSource FiveCylinder

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {rot : Data G} {n : ℕ} (s : NativeBandCells.Cells G rot cycle n) (size : 4 ≤ n)
  (tri : Triangular rot) (cyc : rot.IsVertexwiseCyclic)
  (sphere : SphericalSixStarSupply.Sphere G rot) (low : ∀ v, 4 ≤ G.degree v)

private theorem pos {k : ℕ} (h : 4 ≤ k) : 0 < k := by omega

local notation "R" => capSystem s no_fixed (pos size) tri cyc no_two 0 FiveCylinder.cyclic
local notation "C" => caps s no_fixed (pos size) tri cyc no_two 0 FiveCylinder.cyclic sphere low
local notation "eqv" =>
  vertexEquiv s no_fixed (pos size) tri cyc no_two 0 FiveCylinder.cyclic sphere

abbrev smaller := CappedBand.system cycle R C 0 0 no_fixed
local notation "T" => smaller s size tri cyc sphere low

theorem smaller_geometry : EulerianSphere.Geometry T :=
  CappedBand.geometry cycle R C 0 0 no_fixed

theorem dart_saving : Fintype.card (T).D + 30*n = Fintype.card G.Dart := by
  rw [actual_source_darts (k := n) (p := 0) s no_fixed (pos size) tri cyc no_two 0
    FiveCylinder.cyclic sphere low]
  change Fintype.card (CappedBand.Dart (I := Column) R 0) + 30*n =
    Fintype.card (CappedBand.Dart (I := Column) R n)
  rw [CappedBand.dart_count,CappedBand.dart_count]
  simp only [Column,Fintype.card_fin]
  ring

theorem strict_drop : Fintype.card (T).D < Fintype.card G.Dart := by
  have count := dart_saving s size tri cyc sphere low
  omega

theorem native_lift (c : (rotationPrimalGraph T).Coloring Colour) :
    ∃ d : G.Coloring Colour, ∀ side
      (v : NativeBandSource.Region s no_fixed (pos size) tri cyc no_two 0 FiveCylinder.cyclic side),
      d v.val = c (.inl ⟨side,v⟩) := by
  obtain ⟨field,agree⟩ := inflate R C size c
  let hom := originalHom s no_fixed (pos size) tri cyc no_two 0 FiveCylinder.cyclic sphere low
  refine ⟨.mk (fun v => field (hom v)) (fun e => field.valid (hom.map_adj e)),?_⟩
  intro side v
  have atCap : (eqv).symm v.val = .inl ⟨side,v⟩ :=
    (eqv).symm_apply_eq.mpr rfl
  change field ((eqv).symm v.val) = _
  rw [atCap,agree]

end
end FourColor.FiveRingReturn
