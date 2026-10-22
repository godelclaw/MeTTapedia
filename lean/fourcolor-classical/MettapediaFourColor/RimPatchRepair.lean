import MettapediaFourColor.RimPatchOccurrence
import MettapediaFourColor.InducedCoreReconstruction
import MettapediaFourColor.SingleClusterCarrier
import MettapediaFourColor.QuotientDartColoring

/-!
# Complete smaller-witness reconstruction for both coupled rim shapes

The chorded and unchorded cores use their uniform joint path arguments.
The rest of the proof uses the same connected fibre and actual exterior
observations. Planarity and strict retained-dart descent are supplied by
the existing connected-cluster carrier, independently of noncolourability.
-/

namespace FourColor.RimPatchRepair

open SimpleGraph RimPatchOccurrence
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap

noncomputable section

variable {V : Type*} {G : SimpleGraph V} (P : RimPatchOccurrence.Data G)

theorem list_repair (a : Color) (upper : Fin (P.p + 1) → Color)
    (lower : Fin (P.q + 1) → Color) (hu : ∀ i, upper i ≠ a) (hl : ∀ i, lower i ≠ a) :
    ∃ field : (core P.chorded P.p P.q).Coloring Color,
      (∀ i, field i ≠ a) ∧
      (∀ i, field (.inr (.inl i)) ≠ upper i) ∧
      (∀ i, field (.inr (.inr i)) ≠ lower i) := by
  cases P.chorded
  · exact ThetaWheelListRepair.repair a upper lower hu
  · exact ChordedThetaListRepair.repair a upper lower hu hl

theorem free_colour (C : P.source.Coloring Color) {v w : V}
    (inside : v ∈ P.cluster) (outside : w ∉ P.cluster) (edge : G.Adj v w) :
    C (P.quotient w) ≠ C none := by
  apply C.valid
  change (G.map P.quotient).Adj (P.quotient w) none
  have different : P.quotient w ≠ P.quotient v := by
    rw [P.quotient_inside inside]
    exact fun same => outside ((SingleClusterQuotient.quotient_none P.cluster w).mp same)
  simpa only [P.quotient_inside inside] using SimpleGraph.map_adj_apply' edge.symm different

theorem retained_proper (C : P.source.Coloring Color) {v w : V}
    (hv : v ∉ P.active) (hw : w ∉ P.active) (edge : G.Adj v w) :
    C (P.quotient v) ≠ C (P.quotient w) := by
  apply C.valid
  apply SimpleGraph.map_adj_apply' edge
  intro same
  rcases (SingleClusterQuotient.quotient_eq P.cluster).mp same with same | ⟨iv,iw⟩
  · exact edge.ne same
  · exact P.rigid_independent v iv hv w iw hw edge

theorem repair_core (C : P.source.Coloring Color) :
    ∃ field : (core P.chorded P.p P.q).Coloring Color,
      ∀ i v, G.Adj (P.petal i) v → v ∉ P.active → field i ≠ C (P.quotient v) := by
  obtain ⟨field,avoids,up,down⟩ := list_repair P (C none)
    (fun i => C (P.quotient (P.upper_free i)))
    (fun i => C (P.quotient (P.lower_free i)))
    (fun i => free_colour P C (P.active_inside _) (P.upper_free_outside i) (P.upper_free_adj i))
    (fun i => free_colour P C (P.active_inside _) (P.lower_free_outside i) (P.lower_free_adj i))
  refine ⟨field,?_⟩
  rintro (b | (i | i)) v edge outside
  · rw [P.quotient_inside (P.junction_ports b v edge outside)]
    exact avoids _
  · rcases P.upper_ports i v edge outside with inside | rfl
    · rw [P.quotient_inside inside]
      exact avoids _
    · exact up i
  · rcases P.lower_ports i v edge outside with inside | rfl
    · rw [P.quotient_inside inside]
      exact avoids _
    · exact down i

theorem reconstruct (C : P.source.Coloring Color) :
    ∃ full : G.Coloring Color, ∀ v, v ∉ P.active → full v = C (P.quotient v) := by
  obtain ⟨field,ports⟩ := repair_core P C
  exact InducedCoreReconstruction.reconstruct P.petal (fun v => C (P.quotient v)) field ports
    (fun _ _ hu hv edge => retained_proper P C hu hv edge)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (R : SimpleGraphDartRotation.Data G) (tri : Triangular R)
  (sphere : SphericalSixStarSupply.Sphere G R)
  (exterior : (G.induce P.clusterᶜ).Connected)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem crosses : ∃ v ∈ P.cluster, ∃ w ∉ P.cluster, G.Adj v w :=
  ⟨P.petal (.inr (.inl 0)),P.active_inside _,P.upper_free 0,
    P.upper_free_outside 0,P.upper_free_adj 0⟩

include sphere exterior in
theorem planar_and_faithful :
    (QuotientDartGeometry.carrier R tri P.quotient).Planar ∧
      ∀ a b : {d : G.Dart // QuotientDartGeometry.keep P.quotient d},
        (QuotientDartGeometry.carrier R tri P.quotient).CNode a b ↔
          P.quotient a.val.fst = P.quotient b.val.fst :=
  SingleClusterCarrier.planar_and_faithful R tri sphere P.cluster
    P.cluster_connected exterior (crosses P)

include sphere exterior in
theorem native_reconstruction
    (k : {d : G.Dart // QuotientDartGeometry.keep P.quotient d} → Color)
    (proper : (QuotientDartGeometry.carrier R tri P.quotient).GraphColoring k) :
    ∃ C : P.source.Coloring Color, ∃ full : G.Coloring Color,
      (∀ d, C (P.quotient d.val.fst) = k d) ∧
      (∀ v, v ∉ P.active → full v = C (P.quotient v)) := by
  have faithful := (planar_and_faithful P R tri sphere exterior).2
  let C := QuotientDartColoring.coloring R tri P.quotient
    (SingleClusterCarrier.label_surjective R sphere P.cluster (crosses P))
    (fun a b same => (faithful a b).mpr same) k proper
  obtain ⟨full,unchanged⟩ := reconstruct P C
  exact ⟨C,full,fun d => QuotientDartColoring.coloring_dart R tri P.quotient
    _ _ k proper d,unchanged⟩

include sphere exterior in
theorem smaller_admissible :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier R tri P.quotient).dual ∧
      Nat.card {d : G.Dart // QuotientDartGeometry.keep P.quotient d} < Nat.card G.Dart := by
  have planar := (planar_and_faithful P R tri sphere exterior).1
  exact ⟨⟨⟨⟨(Hypermap.planar_dual _).mpr planar,
    (Hypermap.bridgeless_dual _).mpr (QuotientDartGeometry.loopless _ _ _)⟩,
      (Hypermap.plain_dual _).mpr (QuotientDartGeometry.plain _ _ _)⟩,
        QuotientDartGeometry.dual_precubic _ _ _⟩,P.strict_darts⟩

end
end FourColor.RimPatchRepair
