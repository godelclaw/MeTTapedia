import MettapediaFourColor.OctahedralJunctionSelection
import MettapediaFourColor.PortedSphereCluster
import MettapediaFourColor.PortedSphereMap

/-!
# The selected joint witness and its literal smaller graph

All six disks project to the common nine-vertex cap. The complete smaller
field is constructed from the same mesh observation as the larger field.
Reconstruction preserves every vertex outside the active disk cores.
The normalized simultaneous quotient is spherical. Independently, a
single contracted disk has a faithful native retained-dart carrier.
-/

namespace FourColor.OctahedralJunctionQuotient

open SimpleGraph Color PortedSphereData PortedSphereAssembly OctahedralJunctionSelection
set_option backward.isDefEq.respectTransparency false

def smallCaps (_ : Port) : CapData := CoupledCapTemplates.collapsed
def targetValue (p : Port) (v : Fin 9) : Color :=
  if p.val < 4 then rename p
    (BinaryBoundaryAnnulus.leftValue (TwoChordReflectedModes.signal (mode p)) v)
  else smallValue v

theorem target_proper : ∀ p : Port, ∀ u v : Fin 9,
    CoupledCapTemplates.collapsed.graph.Adj u v → targetValue p u ≠ targetValue p v := by
  decide +kernel

noncomputable section

def targetField (p : Port) : (smallCaps p).graph.Coloring Color := .mk (targetValue p)
  (fun edge => target_proper p _ _ edge)

theorem target_compatible : ∀ p : Port, ∀ v : Fin 9, ∀ c : AnnularCapData.Column,
    CoupledCapTemplates.collapsed.attach false v c →
      targetValue p v ≠ coreValue (OctahedralJunctionMesh.ring p c) := by decide +kernel

def smallerField : (graph M smallCaps).Coloring Color :=
  colouring M smallCaps coreValue core_proper targetField target_compatible

def capProjection (p : Port) : CappedAnnulus.CapMap (caps p) (smallCaps p) :=
  if h : p.val < 4 then (by
    rw [caps,ite_eq_left h]
    exact TwoChordCap.projection)
  else (by
    rw [caps,ite_eq_right h]
    exact MixedCapFamily.projection .wheel)

def active (p : Port) : Set (Fin (caps p).size) :=
  {v | if p.val < 4 then v.val < 12 ∧ v.val ≠ 2 ∧ v.val ≠ 3
    else 1 ≤ v.val ∧ v.val < 9}

theorem cap_fixed (p : Port) (v : Fin (caps p).size) (outside : v ∉ active p) :
    capField p v = targetField p ((capProjection p).value false v) := by
  fin_cases p
  · exact TwoChordReflectedModes.renamed_fixed (mode 0) (palette 0) v outside
  · exact TwoChordReflectedModes.renamed_fixed (mode 1) (palette 1) v outside
  · exact TwoChordReflectedModes.renamed_fixed (mode 2) (palette 2) v outside
  · exact TwoChordReflectedModes.renamed_fixed (mode 3) (palette 3) v outside
  · exact wheel_fixed v outside
  · exact wheel_fixed v outside

def activeRegion : Set (Vertex M caps) :=
  {x | match x with
    | .inl _ => False
    | .inr ⟨p,v⟩ => v ∈ active p}

theorem joint_reconstructs (v : Vertex M caps) (outside : v ∉ activeRegion) :
    OctahedralJunctionSelection.colouring v =
      smallerField (project M capProjection v) := by
  rcases v with u | ⟨p,v⟩
  · rfl
  · exact cap_fixed p v outside

theorem simultaneous_quotient : (graph M caps).map (project M capProjection) = graph M smallCaps :=
  exact_map M capProjection

theorem source_sphere : SphericalSixStarSupply.Sphere (graph M caps) (rotation M caps) :=
  sphere M caps
theorem smaller_sphere : SphericalSixStarSupply.Sphere (graph M smallCaps) (rotation M smallCaps) :=
  sphere M smallCaps

theorem source_vertices : Fintype.card (Vertex M caps) = 338 := by
  rw [vertex_count]
  change 176+(∑ p : Port, (caps p).size) = 338
  decide +kernel
theorem smaller_vertices : Fintype.card (Vertex M smallCaps) = 230 := by
  rw [vertex_count]
  change 176+(∑ _p : Port, 9) = 230
  decide +kernel

theorem source_darts : Nat.card (graph M caps).Dart = 2016 := by
  have budget := dart_balance M caps
  rw [source_vertices] at budget
  omega
theorem smaller_darts : Nat.card (graph M smallCaps).Dart = 1368 := by
  have budget := dart_balance M smallCaps
  rw [smaller_vertices] at budget
  omega

theorem first_native_geometry :
    FourColor.Hypermap.PlanarBridgelessPlainPrecubic
      (PortedSphereCluster.carrier M caps 0 TwoChordCap.clusterData).dual ∧
    Nat.card (PortedSphereCluster.Dart M caps 0 TwoChordCap.clusterData) <
      Nat.card (graph M caps).Dart :=
  ⟨PortedSphereCluster.admissible M caps 0 TwoChordCap.clusterData,
    PortedSphereCluster.strict_darts M caps 0 TwoChordCap.clusterData 0 1
      (by decide +kernel)
      (by change (0 : TwoChordCap.Cap).val < 20; decide +kernel)
      (by change (1 : TwoChordCap.Cap).val < 20; decide +kernel)⟩

end
end FourColor.OctahedralJunctionQuotient
