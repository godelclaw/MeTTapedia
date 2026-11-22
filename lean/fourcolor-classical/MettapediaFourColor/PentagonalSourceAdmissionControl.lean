import MettapediaFourColor.TwoTipDistinctControl
import MettapediaFourColor.FiveCycleConeDegree

/-!
# An actual source-derived pentagonal cone has a remote degree-four port

The selected faces of the literal distinct-extra source are determined by
three actual vertices of each face. This constructs a face-side cut, not
an assumed decomposition. The generic native disk and cone then contain
a remote port of degree four. Original five/six-source ancestry and
colourability are not asserted by this counterexample to raw admission.
-/
namespace FourColor.PentagonalSourceAdmissionControl

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

abbrev V := TwoTipDistinctControl.V
abbrev graph := FiniteStarRotation.graph TwoTipDistinctControl.star
  TwoTipDistinctControl.symmetric TwoTipDistinctControl.loopless
abbrev source : Data graph := TwoTipDistinctControl.rotation

def cycle : cycleGraph 5 ↪g graph where
  toFun := ![0,20,7,1,15]
  inj' := by decide +kernel
  map_rel_iff' := by decide +kernel

/-- Original source labels, before adding the fresh cone apex. -/
def shore : Finset V := {0,1,2,3,4,5,6,7,13,15,16,17,18,19,20}

def rawTag (d : graph.Dart) : Bool :=
  decide (d.fst ∈ shore ∧ d.snd ∈ shore ∧ (source.vertexRotation d.symm).snd ∈ shore)

theorem tag_step : ∀ d : graph.Dart,
    rawTag (source.vertexRotation d.symm) = rawTag d := by decide +kernel

theorem boundary_check : ∀ d : graph.Dart,
    d.edge ∈ [s(0,20),s(20,7),s(7,1),s(1,15),s(15,0)] ↔
      (rawTag d = true ∧ ¬ rawTag d.symm = true) ∨
      (rawTag d.symm = true ∧ ¬ rawTag d = true) := by decide +kernel

def keptDarts (v : V) : Finset graph.Dart := Finset.univ.filter (fun d =>
  (rawTag d = true ∨ rawTag d.symm = true) ∧ d.fst = v)

theorem kept_three : (keptDarts 1).card = 3 := by decide +kernel

theorem source_minimum_check : ∀ v : V, 5 ≤ (TwoTipDistinctControl.star v).length := by
  decide +kernel

theorem source_upper_check : ∀ v : V, v ≠ 0 → (TwoTipDistinctControl.star v).length ≤ 6 := by
  decide +kernel

theorem unfilled_check : ¬ ∃ v : V, (TwoTipDistinctControl.star v).length = 5 ∧
    ∀ i : Fin 5, graph.Adj v (cycle i) := by decide +kernel

def insideDart : graph.Dart := ⟨(15,0),by decide +kernel⟩
def outsideDart : graph.Dart := ⟨(0,15),by decide +kernel⟩
theorem inside_check : rawTag insideDart = true := by decide +kernel
theorem outside_check : ¬ rawTag outsideDart = true := by decide +kernel

attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype

local instance (priority := 2000) sourceAdj : DecidableRel graph.Adj :=
  fun a b => Classical.propDecidable (graph.Adj a b)

/-- Freeze the same source edge instances used by the generic native adapters. -/
abbrev system := @Data.toRotationSystem V graph source (Fin.fintype 25)
  (instDecidableEqFin 25) (fun a b => Classical.propDecidable (graph.Adj a b))

theorem sourceSphere : @SphericalSixStarSupply.Sphere V (Fin.fintype 25)
    (instDecidableEqFin 25) graph (fun a b => Classical.propDecidable (graph.Adj a b))
    source := by
  have same : TwoTipDistinctControl.instDecidableRelVAdjGraph =
      (fun a b => Classical.propDecidable (graph.Adj a b)) := Subsingleton.elim _ _
  exact same ▸ TwoTipDistinctControl.sphere

def faceTag : OrbitFace system → Bool := Quotient.lift rawTag (by
  intro a b same
  change system.phi.SameCycle a b at same
  exact congr_of_sameCycle (f := system.phi) (F := rawTag) tag_step same)

def side (f : OrbitFace system) : Prop := faceTag f = true

theorem side_at (d : graph.Dart) : side (dartOrbitFace system d) ↔ rawTag d = true := Iff.rfl

theorem cut : NativeFaceSideRotation.Cut system side (FiveCycleNativeDisk.cut cycle) := by
  intro d
  have original := FiveCycleNativeDisk.cut_member source cycle d
  change system.edgeOf d ∈ FiveCycleNativeDisk.cut cycle ↔ _ at original
  change _ ↔ (rawTag d = true ∧ ¬ rawTag d.symm = true) ∨
    (rawTag d.symm = true ∧ ¬ rawTag d = true)
  exact original.trans (boundary_check d)

theorem source_degree (v : V) : graph.degree v = (TwoTipDistinctControl.star v).length :=
  (graph.degree_instance_independent v _ _).trans
    (FiniteStarRotation.degree_eq_length TwoTipDistinctControl.star
      TwoTipDistinctControl.symmetric TwoTipDistinctControl.loopless
      TwoTipDistinctControl.nodup v)

theorem source_minimum (v : V) : 5 ≤ graph.degree v := by
  rw [source_degree]
  exact source_minimum_check v

theorem source_upper (v : V) (away : v ≠ 0) : graph.degree v ≤ 6 := by
  rw [source_degree]
  exact source_upper_check v away

theorem unfilled : ¬ ∃ v : V, graph.degree v = 5 ∧ ∀ i : Fin 5, graph.Adj v (cycle i) := by
  rintro ⟨v,five,all⟩
  rw [source_degree] at five
  exact unfilled_check ⟨v,five,all⟩

theorem selected : Nonempty {f // side f} := ⟨⟨dartOrbitFace system insideDart,inside_check⟩⟩
theorem other : Nonempty {f // ¬ side f} := ⟨⟨dartOrbitFace system outsideDart,outside_check⟩⟩

local notation "S" => FiveCycleNativeDisk.raw source cycle side cut
local notation "H" => FiveCycleNativeCone.graph source cycle side cut

local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

theorem spherical : SphericalSixStarSupply.Sphere (H)
    (FiveCycleNativeCone.data source sourceSphere cycle side cut) :=
  FiveCycleNativeCone.spherical source sourceSphere cycle side cut

theorem minimum : ∀ v : NativeDiskCone.Vertex (S), 4 ≤ (H).degree v :=
  FiveCycleConeDegree.minimum source sourceSphere cycle side cut source_minimum

theorem upper : ∀ v : NativeDiskCone.Vertex (S),
    v ≠ FiveCycleNativeCone.port source cycle side cut 0 → (H).degree v ≤ 6 :=
  FiveCycleConeDegree.off_core_upper source sourceSphere cycle side cut 0 rfl source_upper

theorem strict_darts : Nat.card (H).Dart < Nat.card graph.Dart :=
  FiveCycleNativeCone.strict_darts source sourceSphere cycle side cut source_minimum
    unfilled selected other

theorem remote_degree : (H).degree (FiveCycleNativeCone.port source cycle side cut 3) = 4 := by
  rw [FiveCycleConeDegree.at_port source sourceSphere cycle side cut]
  rw [EulerianDartDeletion.degree_eq]
  change (Finset.univ.filter (fun d : graph.Dart =>
    NativeFaceSideRotation.keep system side d ∧ d.fst = 1)).card + 1 = 4
  have same : (Finset.univ.filter (fun d : graph.Dart =>
      NativeFaceSideRotation.keep system side d ∧ d.fst = 1)) = keptDarts 1 := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,keptDarts,
      NativeFaceSideRotation.keep,side_at]
    rfl
  rw [same,kept_three]

theorem remote_failure : ¬ ∀ v : NativeDiskCone.Vertex (S),
    v ≠ FiveCycleNativeCone.port source cycle side cut 0 →
    ¬ (H).Adj (FiveCycleNativeCone.port source cycle side cut 0) v → 5 ≤ (H).degree v := by
  intro remote
  have away : FiveCycleNativeCone.port source cycle side cut 3 ≠
      FiveCycleNativeCone.port source cycle side cut 0 := by
    intro same
    exact (by decide : (3 : Fin 5) ≠ 0)
      (FiveCycleNativeCone.port_injective source cycle side cut same)
  have apart : ¬ (H).Adj (FiveCycleNativeCone.port source cycle side cut 0)
      (FiveCycleNativeCone.port source cycle side cut 3) := by
    rw [FiveCycleNativeCone.port_adjacency source sourceSphere cycle side cut]
    decide
  have bound := remote _ away apart
  rw [remote_degree] at bound
  omega

/-- The actual generic cap is spherical and strictly smaller, but not remotely admitted. -/
theorem actual_obstruction :
    SphericalSixStarSupply.Sphere (H)
      (FiveCycleNativeCone.data source sourceSphere cycle side cut) ∧
    (∀ v : NativeDiskCone.Vertex (S), 4 ≤ (H).degree v) ∧
    (∀ v : NativeDiskCone.Vertex (S),
      v ≠ FiveCycleNativeCone.port source cycle side cut 0 → (H).degree v ≤ 6) ∧
    Nat.card (H).Dart < Nat.card graph.Dart ∧
    ¬ (∀ v : NativeDiskCone.Vertex (S),
      v ≠ FiveCycleNativeCone.port source cycle side cut 0 →
      ¬ (H).Adj (FiveCycleNativeCone.port source cycle side cut 0) v → 5 ≤ (H).degree v) :=
  ⟨spherical,minimum,upper,strict_darts,remote_failure⟩

end
end FourColor.PentagonalSourceAdmissionControl
