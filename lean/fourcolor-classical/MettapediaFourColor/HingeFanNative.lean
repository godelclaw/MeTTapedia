import MettapediaFourColor.HingeFanCaps
import MettapediaFourColor.NativeBandSourceFold

/-!
# Native separation at any positive number of interior five-rings

The cell chart determines the two disks, the fan roots and both smaller
maps before a colouring is requested. Their total number of darts is
strictly smaller. Each palette permutation acts on an entire shore.
-/
namespace FourColor.FiveRingReturn.FanNative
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
  {rot : Data G} {n : ℕ} (s : NativeBandCells.Cells G rot cycle n) (size : 0 < n)
  (tri : Triangular rot) (cyc : rot.IsVertexwiseCyclic)
  (sphere : SphericalSixStarSupply.Sphere G rot) (low : ∀ v, 4 ≤ G.degree v)

local notation "R" => capSystem s no_fixed size tri cyc no_two 0 FiveCylinder.cyclic
local notation "C" => caps s no_fixed size tri cyc no_two 0 FiveCylinder.cyclic sphere low
local notation "eqv" => vertexEquiv s no_fixed size tri cyc no_two 0 FiveCylinder.cyclic sphere

theorem plain (side : Bool) : NativeSimpleCore.Simple (R side) := by
  intro a b source target
  exact SimpleGraph.Dart.ext _ _ (Prod.ext source target)

local notation "simpleCaps" => plain s size tri cyc
abbrev child := FanCaps.child R C simpleCaps
abbrev Field := FanCaps.Field R C simpleCaps
abbrev count := FanCaps.size R C simpleCaps
local notation "darts" => count s size tri cyc sphere low

theorem geometry (side : Bool) : FanCaps.spherical R C simpleCaps side :=
  FanCaps.geometry R C simpleCaps side

theorem total : darts false + darts true + (30*n + 12) =
    Fintype.card G.Dart := by
  rw [actual_source_darts (k := n) (p := 0) s no_fixed size tri cyc no_two 0
    FiveCylinder.cyclic sphere low,Fintype.card_eq_nat_card]
  exact FanCaps.total R C simpleCaps n

theorem strict_drop (side : Bool) : darts side < Fintype.card G.Dart := by
  have count := total s size tri cyc sphere low
  cases side <;> omega

set_option maxHeartbeats 800000 in
-- Compare the two child rotations and the cap equivalence at their actual region types.
theorem reconstruct (c : ∀ side, Field s size tri cyc sphere low side) :
    ∃ (d : G.Coloring Colour) (p : Bool → Fan.Palette), ∀ side
      (v : NativeBandSource.Region s no_fixed size tri cyc no_two 0 FiveCylinder.cyclic side),
      d v.val = p side (c side (FanCaps.old R C simpleCaps side v)) := by
  obtain ⟨field,p,agree⟩ := FanCaps.join R C simpleCaps (n := n) size c
  let hom := originalHom s no_fixed size tri cyc no_two 0 FiveCylinder.cyclic sphere low
  refine ⟨.mk (fun v => field (hom v)) (fun e => field.valid (hom.map_adj e)),p,?_⟩
  intro side v
  have atCap : (eqv).symm v.val = .inl ⟨side,v⟩ :=
    (eqv).symm_apply_eq.mpr rfl
  change field ((eqv).symm v.val) = _
  rw [atCap,agree]

end
section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

theorem reduce {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {rot : Data G} {n : ℕ} (s : NativeBandCells.Cells G rot cycle n) (size : 0 < n)
    (tri : Triangular rot) (cyc : rot.IsVertexwiseCyclic)
    (sphere : SphericalSixStarSupply.Sphere G rot) (low : ∀ v, 4 ≤ G.degree v)
    (ih : FanCaps.Below (Fintype.card G.Dart)) : G.Colorable 4 := by
  obtain ⟨c⟩ := FanCaps.supply
    (capSystem s no_fixed size tri cyc no_two 0 FiveCylinder.cyclic)
    (caps s no_fixed size tri cyc no_two 0 FiveCylinder.cyclic sphere low)
    (plain s size tri cyc) (strict_drop s size tri cyc sphere low) ih
  obtain ⟨d,_⟩ := reconstruct s size tri cyc sphere low c
  exact ⟨d⟩

end
end FourColor.FiveRingReturn.FanNative
