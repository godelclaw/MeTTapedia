import MettapediaFourColor.FiveCycleFanAdjacency
import MettapediaFourColor.PentagonalSourceFanAdmissionControl
import MettapediaFourColor.NativeSecondaryRemoteEar

/-!
# The actual source fan supplies the paid remote-ear profile

Its degree-three ear has neighbour degrees seven, six and six.
Original five/six-source ancestry is not asserted.
-/
namespace FourColor.PentagonalSourceFanEar

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere
noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

def insideDart : PentagonalSourceAdmissionControl.graph.Dart := ⟨(2,1),by decide +kernel⟩
theorem inside_kept : PentagonalSourceAdmissionControl.rawTag insideDart = true := by
  decide +kernel

theorem kept_neighbours : ∀ d : PentagonalSourceAdmissionControl.graph.Dart,
    (PentagonalSourceAdmissionControl.rawTag d = true ∨
      PentagonalSourceAdmissionControl.rawTag d.symm = true) → d.fst = 1 →
      d.snd = 2 ∨ d.snd = 7 ∨ d.snd = 15 := by decide +kernel

def oddLabels : Finset PentagonalSourceAdmissionControl.V :=
  {1,3,4,5,7,13,16,17,18,19,20}

theorem odd_labels_card : oddLabels.card = 11 := by decide +kernel

theorem odd_labels_check : ∀ d : PentagonalSourceAdmissionControl.graph.Dart,
    (PentagonalSourceAdmissionControl.rawTag d = true ∨
      PentagonalSourceAdmissionControl.rawTag d.symm = true) →
    Odd (TwoTipDistinctControl.star d.fst).length → d.fst ∈ oddLabels := by decide +kernel

theorem kept_last : (PentagonalSourceAdmissionControl.keptDarts 15).card = 5 := by
  decide +kernel

attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
local instance (priority := 2000) sourceAdj :
    DecidableRel PentagonalSourceAdmissionControl.graph.Adj :=
  fun a b => Classical.propDecidable (PentagonalSourceAdmissionControl.graph.Adj a b)
local notation "source" => PentagonalSourceAdmissionControl.source
local notation "sphere" => PentagonalSourceAdmissionControl.sourceSphere
local notation "C" => PentagonalSourceAdmissionControl.cycle
local notation "side" => PentagonalSourceAdmissionControl.side
local notation "cut" => PentagonalSourceAdmissionControl.cut
local notation "S" => FiveCycleNativeDisk.raw (source) (C) (side) (cut)
local notation "R" => PentagonalSourceFanAdmissionControl.map
local notation "p" => PentagonalSourceFanAdmissionControl.point
abbrev Vertex := FiveCycleFanFillings.Vertex (source) (sphere) (C) (side) (cut) 2
local instance : DecidableEq Vertex := Subtype.instDecidableEq
local instance : DecidableEq (FiveCycleFanFillings.Edge
    (source) (sphere) (C) (side) (cut) 2) := Subtype.instDecidableEq
local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

def inner : NativeFaceSideRotation.Vertex PentagonalSourceAdmissionControl.system (side) :=
  ⟨2,⟨insideDart,Or.inl inside_kept,rfl⟩⟩
abbrev innerPoint := FiveCycleFanFillings.old (source) (sphere) (C) (side) (cut) 2 inner

set_option maxHeartbeats 1000000 in
-- Compare the actual retained fan vertex with its source-degree field.
theorem inner_degree : degree (R) innerPoint = 6 := by
  have away : inner.val ∉ InducedFiveCycleShores.vertices (C) := by decide +kernel
  have same := FiveCycleFanDegree.interior (source) (sphere) (C) (side) (cut) 2 inner away
  have oldDegree : PentagonalSourceAdmissionControl.graph.degree inner.val = 6 :=
    (PentagonalSourceAdmissionControl.graph.degree_instance_independent _ _ _).trans
      (PentagonalSourceAdmissionControl.source_degree 2)
  exact same.trans oldDegree

set_option maxHeartbeats 1000000 in
-- The retained-port degree account compares the actual cone and source indices.
theorem last_degree : degree (R) (p 4) = 6 := by
  have account := FiveCycleFanDegree.at_port (source) (sphere) (C) (side) (cut) 2 4
  rw [PentagonalSourceConeNormalization.port_degree] at account
  change degree (R) (p 4) + 4 * (if (4 : Fin 5) = 2 then 1 else 0) +
    (if (4 : Fin 5) = 2 + 1 then 1 else 0) +
    (if (4 : Fin 5) = 2 - 1 then 1 else 0) =
    (PentagonalSourceAdmissionControl.keptDarts 15).card + 1 +
      (if (4 : Fin 5) = 2 then 5 else 0) at account
  rw [kept_last] at account
  norm_num at account
  exact account

theorem point_injective : Function.Injective (p) := by
  intro i j same
  exact FiveCycleNativePorts.port_injective (source) (C) (side) (cut)
    (FiveCycleFanFillings.old_injective (source) (sphere) (C) (side) (cut) 2 same)

theorem neighbours (v : Vertex) (edge : (rotationPrimalGraph (R)).Adj (p 3) v) :
    v = p 2 ∨ v = p 4 ∨ v = innerPoint := by
  obtain ⟨w,rfl⟩ := FiveCycleFanFillings.old_surjective
    (source) (sphere) (C) (side) (cut) 2 v
  rcases ((FiveCycleFanAdjacency.adjacency (source) (sphere) (C) (side) (cut) 2
    (FiveCycleNativePorts.port (source) (C) (side) (cut) 3) w).mp edge).2 with
    kept | ⟨bad,_⟩ | ⟨atRoot,_⟩
  · obtain ⟨d,first,last⟩ := kept
    have retained := d.property
    change NativeFaceSideRotation.keep PentagonalSourceAdmissionControl.system (side) d.val
      at retained
    simp only [NativeFaceSideRotation.keep,PentagonalSourceAdmissionControl.side_at] at retained
    have atEar := congrArg Subtype.val first
    change d.val.fst = 1 at atEar
    have atTarget := congrArg Subtype.val last
    change d.val.snd = w.val at atTarget
    rcases kept_neighbours d.val retained atEar with two | seven | fifteen
    · exact Or.inr (Or.inr (congrArg
        (FiveCycleFanFillings.old (source) (sphere) (C) (side) (cut) 2)
        (Subtype.ext (atTarget.symm.trans two))))
    · exact Or.inl (congrArg
        (FiveCycleFanFillings.old (source) (sphere) (C) (side) (cut) 2)
        (Subtype.ext (atTarget.symm.trans seven)))
    · exact Or.inr (Or.inl (congrArg
        (FiveCycleFanFillings.old (source) (sphere) (C) (side) (cut) 2)
        (Subtype.ext (atTarget.symm.trans fifteen))))
  · exact False.elim ((by decide : (3 : Fin 5) ≠ 2)
      (FiveCycleNativePorts.port_injective (source) (C) (side) (cut) bad))
  · exact Or.inl (congrArg
      (FiveCycleFanFillings.old (source) (sphere) (C) (side) (cut) 2) atRoot)

def earDart : (R).D :=
  (FiveCycleFanFillings.root_adjacent (source) (sphere) (C) (side) (cut) 2 3
    (by decide)).symm.choose

theorem ear_source : (R).vertOf earDart = p 3 :=
  (FiveCycleFanFillings.root_adjacent (source) (sphere) (C) (side) (cut) 2 3
    (by decide)).symm.choose_spec.1

theorem ear_target : (R).vertOf ((R).alpha earDart) = p 2 :=
  (FiveCycleFanFillings.root_adjacent (source) (sphere) (C) (side) (cut) 2 3
    (by decide)).symm.choose_spec.2

theorem three : degree (R) ((R).vertOf earDart) = 3 := by
  rw [ear_source]
  exact PentagonalSourceFanAdmissionControl.three_at_ear

theorem first_neighbour : NativeThreeStar.neighbour (R) earDart 0 = p 2 := by
  change (R).vertOf ((R).alpha (((R).rho ^ (0 : Fin 3).val) earDart)) = p 2
  simpa only [Fin.val_zero,pow_zero,Equiv.Perm.one_apply] using ear_target

set_option maxHeartbeats 1000000 in
-- Identify actual cyclic neighbours through the complete source-edge reflection.
theorem profile (i : Fin 3) : degree (R) (NativeThreeStar.neighbour (R) earDart i) =
    if i = 0 then 7 else 6 := by
  by_cases zero : i = 0
  · subst i
    rw [first_neighbour]
    exact PentagonalSourceFanAdmissionControl.seven_at_secondary
  · rw [ite_eq_right zero]
    have adjacent : (rotationPrimalGraph (R)).Adj (p 3)
        (NativeThreeStar.neighbour (R) earDart i) := by
      refine ⟨NativeThreeStar.spoke (R) earDart i,?_,rfl⟩
      exact (NativeThreeStar.spoke_source (R) earDart i).trans ear_source
    rcases neighbours _ adjacent with root | last | inside
    · have same : i = 0 := NativeThreeStar.neighbour_injective (R) earDart
        (FiveCycleFanFillings.spherical (source) (sphere) (C) (side) (cut) 2) three
        (root.trans first_neighbour.symm)
      exact (zero same).elim
    · rw [last]
      exact last_degree
    · rw [inside]
      exact inner_degree

end
end FourColor.PentagonalSourceFanEar
