import MettapediaFourColor.PentagonalSourceConeNormalization
import MettapediaFourColor.FiveCycleFanDegree

/-!
# An actual source fan requires normalization at every possible marker

The specified fan of the preserved source has two distinct degree-seven
vertices and a degree-three boundary ear. No marker supplies a noncore
upper bound of six on the raw output. This is a failure of raw admission,
not a claim that the map cannot be coloured or normalized. Original
five/six-source ancestry is not asserted.
-/
namespace FourColor.PentagonalSourceFanAdmissionControl

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

theorem kept_secondary : (PentagonalSourceAdmissionControl.keptDarts 7).card = 5 := by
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
local notation "H" => FiveCycleNativeCone.graph (source) (C) (side) (cut)
local notation "p" => FiveCycleNativeCone.port (source) (C) (side) (cut)

local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

abbrev map := FiveCycleFanFillings.map (source) (sphere) (C) (side) (cut) 2
abbrev point (i : Fin 5) := FiveCycleFanFillings.old (source) (sphere) (C) (side) (cut) 2
  (FiveCycleNativePorts.port (source) (C) (side) (cut) i)

local instance : DecidableEq
    (FiveCycleFanFillings.Vertex (source) (sphere) (C) (side) (cut) 2) := Subtype.instDecidableEq
local instance : DecidableEq
    (FiveCycleFanFillings.Edge (source) (sphere) (C) (side) (cut) 2) := Subtype.instDecidableEq

theorem cone_secondary : (H).degree (p 2) = 6 := by
  rw [PentagonalSourceConeNormalization.port_degree]
  change (PentagonalSourceAdmissionControl.keptDarts 7).card + 1 = 6
  rw [kept_secondary]

theorem seven_at_core : degree map (point 0) = 7 := by
  have account := FiveCycleFanDegree.at_port (source) (sphere) (C) (side) (cut) 2 0
  rw [PentagonalSourceConeNormalization.core_degree] at account
  norm_num at account
  exact account

theorem seven_at_secondary : degree map (point 2) = 7 := by
  have account := FiveCycleFanDegree.at_port (source) (sphere) (C) (side) (cut) 2 2
  rw [cone_secondary] at account
  simp only [show (2 : Fin 5) - 1 = 1 by decide] at account
  norm_num at account
  change degree map (point 2) + 4 + (if (2 : Fin 5) = 1 then 1 else 0) = 11 at account
  simp only [show (2 : Fin 5) ≠ 1 by decide,ite_false,Nat.add_zero] at account
  omega

theorem three_at_ear : degree map (point 3) = 3 := by
  have account := FiveCycleFanDegree.at_port (source) (sphere) (C) (side) (cut) 2 3
  rw [PentagonalSourceAdmissionControl.remote_degree] at account
  simp only [show (2 : Fin 5) + 1 = 3 by decide,
    show (2 : Fin 5) - 1 = 1 by decide,
    show (3 : Fin 5) ≠ 2 by decide,show (3 : Fin 5) ≠ 1 by decide,
    ite_false,ite_true] at account
  norm_num at account
  change degree map (point 3) + 1 = 4 at account
  omega

theorem distinct : point 0 ≠ point 2 := by
  intro same
  have old := FiveCycleFanFillings.old_injective (source) (sphere) (C) (side) (cut) 2 same
  have indices := FiveCycleNativePorts.port_injective (source) (C) (side) (cut) old
  exact (by decide : (0 : Fin 5) ≠ 2) indices

theorem no_marker : ¬ ∃ core, ∀ v, v ≠ core → degree map v ≤ 6 := by
  rintro ⟨core,upper⟩
  by_cases same : core = point 0
  · have bound := upper (point 2) (by rw [same]; exact distinct.symm)
    rw [seven_at_secondary] at bound
    omega
  · have bound := upper (point 0) (fun equal => same equal.symm)
    rw [seven_at_core] at bound
    omega

theorem minimum (v : FiveCycleFanFillings.Vertex (source) (sphere) (C) (side) (cut) 2) :
    3 ≤ degree map v :=
  FiveCycleFanDegree.minimum (source) (sphere) (C) (side) (cut)
    PentagonalSourceAdmissionControl.source_minimum 2 v

theorem upper_except
    (v : FiveCycleFanFillings.Vertex (source) (sphere) (C) (side) (cut) 2)
    (atCore : v ≠ point 0) (atSecondary : v ≠ point 2) : degree map v ≤ 6 :=
  FiveCycleFanDegree.upper_except (source) (sphere) (C) (side) (cut)
    PentagonalSourceAdmissionControl.source_upper 2 v atCore atSecondary

theorem strict_darts : Nat.card map.D < Nat.card PentagonalSourceAdmissionControl.system.D :=
  FiveCycleFanFillings.strict_darts (source) (sphere) (C) (side) (cut)
    (fun v => (by decide : 3 ≤ 5).trans (PentagonalSourceAdmissionControl.source_minimum v))
    PentagonalSourceAdmissionControl.selected PentagonalSourceAdmissionControl.other 2

theorem actual_obstruction : Geometry map ∧
    Nat.card map.D < Nat.card PentagonalSourceAdmissionControl.system.D ∧
    (∀ v, 3 ≤ degree map v) ∧
    degree map (point 0) = 7 ∧ degree map (point 2) = 7 ∧ degree map (point 3) = 3 ∧
    ¬ ∃ core, ∀ v, v ≠ core → degree map v ≤ 6 :=
  ⟨FiveCycleFanFillings.spherical (source) (sphere) (C) (side) (cut) 2,
    strict_darts,minimum,seven_at_core,seven_at_secondary,three_at_ear,no_marker⟩

end
end FourColor.PentagonalSourceFanAdmissionControl
