import MettapediaFourColor.MixedDiamondControlChain
import MettapediaFourColor.MixedDiamondControlDarts

/-!
# Closed joint reconstruction of the literal mixed wheel control

The actual exterior disk supplies the shared diamond repair hypotheses.
The actual ten-vertex sphere is independently coloured, one complete field
reconstructs the contracted exterior through all low-star steps, and the
ambient repair restores the diamond. The two independent initial ears are
then restored together. Both endpoint spheres and strict actual dart descent
are proved. Original-source reachability and universal supply are not claimed.
-/
namespace FourColor.MixedDiamondControlReconstruction
open SimpleGraph MixedDiamondControlData

abbrev exterior := MixedDiamondControlExterior.graph
abbrev expanded := AmbientDiamondContractRepair.source exterior port

instance (i : Fin 4) : DecidablePred (AmbientDiamondContractRepair.attachment port i) :=
  fun v => inferInstanceAs (Decidable (∃ j : Fin 8,
    port j = v ∧ DiamondBoundarySummary.attachments 1 1 i j))

instance : DecidableRel expanded.Adj := by
  rintro (v | i) (w | j) <;>
    dsimp only [expanded, AmbientDiamondContractRepair.source,
      Mettapedia.GraphTheory.FourColor.DiamondBoundaryElimination.graph] <;> infer_instance

theorem port_injective : Function.Injective port := by decide +kernel
theorem no_first_chord : ¬ exterior.Adj (port 0) (port 2) := by decide +kernel
theorem no_second_chord : ¬ exterior.Adj (port 4) (port 6) := by decide +kernel

theorem boundary_order : MixedDiamondControlExterior.ring.map (fun d => d.fst) =
    AmbientDiamondContractRepair.ports port := by decide +kernel

theorem expanded_colourable (C : MixedDiamondControlTerminal.graph.Coloring (Fin 4)) :
    expanded.Colorable 4 :=
  AmbientDiamondContractRepair.colourable exterior port port_injective
    MixedDiamondControlExterior.boundary_edges no_first_chord no_second_chord
    MixedDiamondControlExterior.rotation MixedDiamondControlExterior.cyclic
    MixedDiamondControlExterior.planar MixedDiamondControlExterior.ring
    MixedDiamondControlExterior.boundary MixedDiamondControlExterior.distinct
    MixedDiamondControlExterior.triangles boundary_order
    (MixedDiamondControlChain.contracted_colourable C)

def ears : Set (Fin 27) := {25,26}
instance : DecidablePred (· ∈ ears) := fun v =>
  inferInstanceAs (Decidable (v = 25 ∨ v = 26))

theorem independent : ∀ u ∈ ears, ∀ v ∈ ears, ¬ MixedDiamondControlSource.graph.Adj u v :=
  by decide +kernel

theorem source_edges_exact : ∀ u v : Fin 27, u ∉ ears → v ∉ ears →
    (MixedDiamondControlSource.graph.Adj u v ↔
      expanded.Adj (sourceCoordinate u) (sourceCoordinate v)) := by decide +kernel

theorem retained_edges (u v : Fin 27) (left : u ∉ ears) (right : v ∉ ears)
    (edge : MixedDiamondControlSource.graph.Adj u v) :
    expanded.Adj (sourceCoordinate u) (sourceCoordinate v) :=
  (source_edges_exact u v left right).mp edge

theorem coordinates_injective : ∀ u v : Fin 27, u ∉ ears → v ∉ ears →
    sourceCoordinate u = sourceCoordinate v → u = v := by decide +kernel

theorem coordinates_surjective : ∀ w : Fin 21 ⊕ Fin 4,
    ∃ v : Fin 27, v ∉ ears ∧ sourceCoordinate v = w := by decide +kernel

noncomputable def sourceIso :
    (MixedDiamondControlSource.graph.induce earsᶜ) ≃g expanded where
  toEquiv := Equiv.ofBijective (fun v => sourceCoordinate v.val) ⟨by
    intro u v same
    exact Subtype.ext (coordinates_injective u.val v.val u.property v.property same), by
    intro w
    obtain ⟨v, outside, same⟩ := coordinates_surjective w
    exact ⟨⟨v, outside⟩, same⟩⟩
  map_rel_iff' := fun {u v} => (source_edges_exact u.val v.val u.property v.property).symm

def exteriorKeep (v : Fin 27) : Bool :=
  if v = 25 ∨ v = 26 then false else (sourceCoordinate v).isLeft

theorem exterior_edges_exact : ∀ u v : Fin 21, exterior.Adj u v ↔
    MixedDiamondControlSource.graph.Adj (sourceExterior u) (sourceExterior v) :=
  by decide +kernel

theorem exterior_rotation : ∀ v : Fin 21, ∃ shift : Fin 8,
    MixedDiamondControlExterior.star v =
      (((MixedDiamondControlSource.star (sourceExterior v)).filter exteriorKeep).map
        exteriorCoordinate).rotate shift.val := by decide +kernel

theorem ear_neighbours : ∀ u ∈ ears, ∀ v : Fin 27,
    MixedDiamondControlSource.graph.Adj u v →
      ∃ i : Fin 3, sourceCoordinate v = earPorts u i := by decide +kernel

theorem reconstruct (C : MixedDiamondControlTerminal.graph.Coloring (Fin 4)) :
    MixedDiamondControlSource.graph.Colorable 4 := by
  obtain ⟨whole⟩ := expanded_colourable C
  obtain ⟨full, _⟩ := ThreeImageReconstruction.reconstruct
    MixedDiamondControlSource.graph expanded ears sourceCoordinate earPorts
    independent retained_edges ear_neighbours whole
  exact ⟨full⟩

theorem colourable : MixedDiamondControlSource.graph.Colorable 4 :=
  reconstruct MixedDiamondControlTerminal.colourable.some

theorem strict_darts :
    Nat.card MixedDiamondControlTerminal.rotation.toRotationSystem.D <
      Nat.card MixedDiamondControlSource.rotation.toRotationSystem.D := by
  change Nat.card MixedDiamondControlTerminal.graph.Dart <
    Nat.card MixedDiamondControlSource.graph.Dart
  simp only [Nat.card_eq_fintype_card, MixedDiamondControlTerminal.darts,
    MixedDiamondControlSource.darts]
  decide

theorem dart_drop :
    Nat.card MixedDiamondControlTerminal.rotation.toRotationSystem.D + 102 =
      Nat.card MixedDiamondControlSource.rotation.toRotationSystem.D := by
  change Nat.card MixedDiamondControlTerminal.graph.Dart + 102 =
    Nat.card MixedDiamondControlSource.graph.Dart
  simp only [Nat.card_eq_fintype_card, MixedDiamondControlTerminal.darts,
    MixedDiamondControlSource.darts]

theorem operation :
    SphericalSixStarSupply.Sphere MixedDiamondControlSource.graph
      MixedDiamondControlSource.rotation ∧
    SphericalSixStarSupply.Sphere MixedDiamondControlTerminal.graph
      MixedDiamondControlTerminal.rotation ∧
    Nat.card MixedDiamondControlTerminal.rotation.toRotationSystem.D <
      Nat.card MixedDiamondControlSource.rotation.toRotationSystem.D ∧
    MixedDiamondControlSource.graph.map completeProjection =
      MixedDiamondControlTerminal.graph ∧
    Function.Injective MixedDiamondControlDarts.dartProjection ∧
    (∀ d : MixedDiamondControlTerminal.graph.Dart,
      MixedDiamondControlDarts.dartProjection d.symm =
        (MixedDiamondControlDarts.dartProjection d).symm) ∧
    ∀ _C : MixedDiamondControlTerminal.graph.Coloring (Fin 4),
      MixedDiamondControlSource.graph.Colorable 4 :=
  ⟨MixedDiamondControlSource.sphere, MixedDiamondControlTerminal.sphere,
    strict_darts, MixedDiamondControlDarts.graph_exact, MixedDiamondControlDarts.injective,
    MixedDiamondControlDarts.reversal, reconstruct⟩

end FourColor.MixedDiamondControlReconstruction
