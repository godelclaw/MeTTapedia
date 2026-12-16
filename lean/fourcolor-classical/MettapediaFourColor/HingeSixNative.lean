import MettapediaFourColor.HingeStraight
import MettapediaFourColor.HingeSixCaps
import MettapediaFourColor.HingeSixSupply

/-!
# Native separation at any positive number of interior six-rings

The cell chart determines the two disks, the inscribed triangles and both smaller
maps before a colouring is requested. Their total number of darts is
strictly smaller. Each palette permutation acts on an entire shore.
-/
namespace FourColor.SixRing.Native
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap CylinderDarts BandStarGeometry
open NativeBandCells.Cells GoertzelV24FaceDualConnectedness
open NativeBandSource FiveRingReturn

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

local notation "R" => capSystem s no_fixed size tri cyc no_two 0 SixRing.cyclic
local notation "C" => caps s no_fixed size tri cyc no_two 0 SixRing.cyclic sphere low
local notation "eqv" => vertexEquiv s no_fixed size tri cyc no_two 0 SixRing.cyclic sphere

theorem plain (side : Bool) : NativeSimpleCore.Simple (R side) := by
  intro a b source target
  exact SimpleGraph.Dart.ext _ _ (Prod.ext source target)

local notation "simpleCaps" => plain s size tri cyc
abbrev child := Caps.child R C simpleCaps
abbrev Field := Caps.Field R C simpleCaps
abbrev count := Caps.size R C simpleCaps
local notation "darts" => count s size tri cyc sphere low

theorem geometry (side : Bool) : Caps.spherical R C simpleCaps side :=
  Caps.geometry R C simpleCaps side

theorem total : darts false + darts true + (36*n + 12) =
    Fintype.card G.Dart := by
  rw [actual_source_darts (k := n) (p := 0) s no_fixed size tri cyc no_two 0
    SixRing.cyclic sphere low,Fintype.card_eq_nat_card]
  exact Caps.total R C simpleCaps n

theorem strict_drop (side : Bool) : darts side < Fintype.card G.Dart := by
  have count := total s size tri cyc sphere low
  cases side <;> omega

set_option maxHeartbeats 800000 in
-- Compare the two child rotations and the cap equivalence at their actual region types.
theorem reconstruct (alt : ∀ side, Disk.Alternates (C side))
    (c : ∀ side, Field s size tri cyc sphere low side) :
    ∃ (d : G.Coloring Colour) (p : Bool → Fan.Palette), ∀ side
      (v : NativeBandSource.Region s no_fixed size tri cyc no_two 0 SixRing.cyclic side),
      d v.val = p side (Caps.readColour R C simpleCaps side (c side) v) := by
  refine Exists.elim (Caps.join R C simpleCaps alt (n := n) size c) fun field h => ?_
  refine Exists.elim h fun p agree => ?_
  let hom := originalHom s no_fixed size tri cyc no_two 0 SixRing.cyclic sphere low
  refine ⟨.mk (fun v => field (hom v)) (fun e => field.valid (hom.map_adj e)),p,?_⟩
  intro side v
  have atCap : (eqv).symm v.val = .inl ⟨side,v⟩ :=
    (eqv).symm_apply_eq.mpr rfl
  change field ((eqv).symm v.val) = _
  exact (congrArg field atCap).trans (agree side v)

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
    (alt : ∀ side, Disk.Alternates
      (caps s no_fixed size tri cyc no_two 0 SixRing.cyclic sphere low side))
    (ih : FanCaps.Below (Fintype.card G.Dart)) : G.Colorable 4 := by
  obtain ⟨c⟩ := Caps.supply
    (capSystem s no_fixed size tri cyc no_two 0 SixRing.cyclic)
    (caps s no_fixed size tri cyc no_two 0 SixRing.cyclic sphere low)
    (plain s size tri cyc) (strict_drop s size tri cyc sphere low) ih
  obtain ⟨d,_⟩ := reconstruct s size tri cyc sphere low alt c
  exact ⟨d⟩


/-- On five/six spheres the two cap conditions follow from the cells.
The induction ranges over all smaller spherical maps. -/
theorem five_six {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {rot : Data G} {n : ℕ} (s : NativeBandCells.Cells G rot cycle n) (size : 0 < n)
    (sphere : SphericalSixStarSupply.Sphere G rot)
    (deg : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (ih : FanCaps.Below (Fintype.card G.Dart)) : G.Colorable 4 := by
  have tri := EulerianDartGeometry.triangular _ (EulerianSphere.ofSimple _ sphere)
  have low (v : V) : 4 ≤ G.degree v := by rcases deg v with h|h <;> omega
  exact reduce s size tri sphere.cyclic sphere low
    (alternating s tri sphere size low deg) ih

/-- One observed straight hexagon of degree-six vertices forces both rims.
This reduction admits arbitrary child colourings. -/
theorem straight {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {rot : Data G} (s : StraightCycle rot 1)
    (sphere : SphericalSixStarSupply.Sphere G rot)
    (deg : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (ih : FanCaps.Below (Fintype.card G.Dart)) : G.Colorable 4 :=
  five_six (s.cells sphere deg (Or.inr rfl)) (by decide) sphere deg ih

end
end FourColor.SixRing.Native
