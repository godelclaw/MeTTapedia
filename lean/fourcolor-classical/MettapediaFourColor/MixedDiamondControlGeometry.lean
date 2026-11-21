import MettapediaFourColor.MixedDiamondControlData
import MettapediaFourColor.NativeSevenOddColouring
import MettapediaFourColor.GraphDiskEuler

/-!
# Actual source, exterior disk and terminal of the mixed diamond control

Every cyclic star, actual dart count, facial return and connectedness witness
is checked independently of colouring. The terminal is coloured by the closed
seven-odd theorem. No colouring table or original certificate is used.
-/

namespace FourColor.MixedDiamondControlSource
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap
noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 27
abbrev star := MixedDiamondControlData.sourceStar

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

def rows : GraphRotationRows.Rows graph := ⟨star, nodup, fun _ _ => Iff.rfl⟩
def outer : graph.Dart := ⟨(0, 1), by decide +kernel⟩
def rotation := rows.rotation outer

theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic outer

theorem descending : ∀ v : V, v ≠ 0 →
    MixedDiamondControlData.sourceParent v ∈ star v ∧
      MixedDiamondControlData.sourceRank (MixedDiamondControlData.sourceParent v) <
        MixedDiamondControlData.sourceRank v := by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0
    MixedDiamondControlData.sourceParent MixedDiamondControlData.sourceRank descending

theorem degree_length (v : V) : graph.degree v = (star v).length := rows.degree v

theorem darts : Fintype.card graph.Dart = 150 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem triangular : Triangular rotation := by unfold Triangular; decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

end
end FourColor.MixedDiamondControlSource

namespace FourColor.MixedDiamondControlTerminal
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap
noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 10
abbrev star := MixedDiamondControlData.terminalStar

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

def rows : GraphRotationRows.Rows graph := ⟨star, nodup, fun _ _ => Iff.rfl⟩
def outer : graph.Dart := ⟨(0, 1), by decide +kernel⟩
def rotation := rows.rotation outer

theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic outer

theorem descending : ∀ v : V, v ≠ 0 →
    MixedDiamondControlData.terminalParent v ∈ star v ∧
      MixedDiamondControlData.terminalRank (MixedDiamondControlData.terminalParent v) <
        MixedDiamondControlData.terminalRank v := by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0
    MixedDiamondControlData.terminalParent MixedDiamondControlData.terminalRank descending

theorem degree_length (v : V) : graph.degree v = (star v).length := rows.degree v

theorem darts : Fintype.card graph.Dart = 48 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem triangular : Triangular rotation := by unfold Triangular; decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

theorem native_degree (v : V) : degree rotation.toRotationSystem v = graph.degree v :=
  EulerianSimpleColouring.degree graph rotation v

theorem native_primal : rotationPrimalGraph rotation.toRotationSystem = graph :=
  EulerianSimpleColouring.primal graph rotation

theorem upper : ∀ v : V, v ≠ 0 → graph.degree v ≤ 6 := by
  simp_rw [degree_length]
  decide +kernel

theorem remote : ∀ v : V, v ≠ 0 → ¬ graph.Adj 0 v → 5 ≤ graph.degree v := by
  simp_rw [degree_length]
  decide +kernel

theorem odd_budget : (NativeCoreParity.oddOutside rotation.toRotationSystem 0).card ≤ 7 := by
  simp only [NativeCoreParity.oddOutside, native_degree, degree_length]
  decide +kernel

theorem colourable : graph.Colorable 4 := by
  have complete := NativeSevenOdd.colourable rotation.toRotationSystem 0
    (EulerianSphere.ofSimple rotation sphere)
    (by simpa only [native_degree] using upper)
    (by simpa only [native_primal, native_degree] using remote) odd_budget
  simpa only [native_primal] using complete

end
end FourColor.MixedDiamondControlTerminal

namespace FourColor.MixedDiamondControlExterior
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap
noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 21
abbrev star := MixedDiamondControlData.exteriorStar

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

def rows : GraphRotationRows.Rows graph := ⟨star, nodup, fun _ _ => Iff.rfl⟩
def outer : graph.Dart := ⟨(0, 1), by decide +kernel⟩
def rotation := rows.rotation outer

theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic outer

theorem descending : ∀ v : V, v ≠ 0 →
    MixedDiamondControlData.exteriorParent v ∈ star v ∧
      MixedDiamondControlData.exteriorRank (MixedDiamondControlData.exteriorParent v) <
        MixedDiamondControlData.exteriorRank v := by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0
    MixedDiamondControlData.exteriorParent MixedDiamondControlData.exteriorRank descending

theorem degree_length (v : V) : graph.degree v = (star v).length := rows.degree v

theorem darts : Fintype.card graph.Dart = 104 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

abbrev port := MixedDiamondControlData.port

theorem boundary_edges : ∀ i : Fin 8, graph.Adj (port i) (port (i + 1)) := by decide +kernel

def boundaryDart (i : Fin 8) : graph.Dart :=
  ⟨(port (i + 4), port (i + 5)), by fin_cases i <;> decide +kernel⟩

def ring : List graph.Dart := List.ofFn boundaryDart

theorem boundary : IsCyclicChain (fun a b => b = rotation.toRotationSystem.phi a) ring := by
  change IsCyclicChain (fun a b : graph.Dart => b = rotation.vertexRotation a.symm)
    [boundaryDart 0, boundaryDart 1, boundaryDart 2, boundaryDart 3,
      boundaryDart 4, boundaryDart 5, boundaryDart 6, boundaryDart 7]
  rw [isCyclicChain_cons]
  decide +kernel

theorem distinct : ring.Nodup := by decide +kernel

def step (p : V × V) : V × V := (p.2, rows.next p.2 p.1)

theorem face_check : ∀ u v : V, graph.Adj u v →
    (u,v) ∉ ring.map Dart.toProd → step (step (step (u,v))) = (u,v) := by decide +kernel

theorem triangles : ∀ d : graph.Dart, d ∉ ring → rotation.toRotationSystem.phi
    (rotation.toRotationSystem.phi (rotation.toRotationSystem.phi d)) = d := by
  intro d outside
  apply Dart.ext
  change step (step (step d.toProd)) = d.toProd
  apply face_check d.fst d.snd d.adj
  rintro member
  obtain ⟨a, inside, same⟩ := List.mem_map.mp member
  exact outside (Dart.toProd_injective same ▸ inside)

theorem covered : Function.Surjective (fun d : graph.Dart => d.fst) := by
  have neighbour : ∀ v : V, ∃ w, graph.Adj v w := by decide +kernel
  intro v
  obtain ⟨w, edge⟩ := neighbour v
  exact ⟨⟨(v,w),edge⟩,rfl⟩

theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  GraphDiskEuler.planar rotation cyclic connected covered ring (by decide +kernel)
    boundary distinct triangles (by
      rw [Nat.card_fin, Nat.card_eq_fintype_card, darts]
      decide +kernel)

end
end FourColor.MixedDiamondControlExterior
