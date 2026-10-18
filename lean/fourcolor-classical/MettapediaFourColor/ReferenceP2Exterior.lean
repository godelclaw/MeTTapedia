import MettapediaFourColor.ReferenceRotationMinimal
import Mettapedia.GraphTheory.FourColor.L0PentagonPairRecognition
import Mettapedia.GraphTheory.FourColor.L0OriginalMinimumSupply
import Mettapedia.GraphTheory.FourColor.CyclicEdgeCutIso

/-! # Actual smaller-map colourings at a reference pentagon pair

The reference minimal map supplies the recognizer's geometric hypotheses.
Its literal exterior has the original six-port coordinates. Sewing the
four-vertex path makes a strictly smaller admitted map, so minimality
supplies an actual Tait colouring. No successful exterior choice is assumed.
The shared-class selection needed to reconstruct the pentagon pair remains
an independent, unproved obligation.
-/

namespace FourColor.ReferenceP2Exterior

open Mettapedia.GraphTheory.FourColor
open ReferenceRotationRealization
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open SimpleGraphDartRotation
open GoertzelV24SimpleGraphFaceDualConnectedness
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open PortTangleKempeHistory
open GoertzelV24PortTangleCommonKempeWeb
open GoertzelV24HexagonPairingTargetAwareBoundary
open NestedKempeRegionExchange PortTangleCircuitMultigraph
open GoertzelV24FaceOrbitIncidence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {D : Type} [Fintype D] [DecidableEq D] (G : Hypermap D)
  (minimal : G.MinimalCounterExample) (point : D)

local instance sourceAdj : DecidableRel
    (rotationPrimalGraph (minimalRotation G minimal point)).Adj := Classical.decRel _

abbrev backing := minimalGraphData G minimal point
abbrev markedDart := primalDartEquiv (minimalRotation G minimal point)
  (minimal_simple G minimal point) point

theorem backed_face_card (d : D) :
    ((backing G minimal point).toRotationSystem.faceOrbit
      (primalDartEquiv (minimalRotation G minimal point)
        (minimal_simple G minimal point) d)).card = G.arity d := by
  exact (RotationSystemExactTransport.faceOrbit_card (minimalRotation G minimal point)
    (backing G minimal point).toRotationSystem
    (primalDartEquiv _ (minimal_simple G minimal point))
    (primalDartEquiv_alpha _ _) (primalDartEquiv_rho _ _) d).symm.trans
      (faceOrbit_card G _ _ point d)

theorem backed_face_lower (d : (backing G minimal point).toRotationSystem.D) :
    5 ≤ ((backing G minimal point).toRotationSystem.faceOrbit d).card := by
  obtain ⟨a,rfl⟩ := (primalDartEquiv (minimalRotation G minimal point)
    (minimal_simple G minimal point)).surjective d
  rw [backed_face_card]
  exact minimal.pentagonal a

theorem first_five (first : G.arity point = 5) :
    ((backing G minimal point).toRotationSystem.faceOrbit (markedDart G minimal point)).card = 5 :=
  (backed_face_card G minimal point point).trans first

theorem second_five (second : G.arity (G.edge point) = 5) :
    ((backing G minimal point).toRotationSystem.faceOrbit
      (markedDart G minimal point).symm).card = 5 := by
  change ((backing G minimal point).toRotationSystem.faceOrbit
    ((primalDartEquiv (minimalRotation G minimal point)
      (minimal_simple G minimal point)) point).symm).card = 5
  rw [← primalDartEquiv_alpha]
  exact (backed_face_card G minimal point (G.edge point)).trans second

include minimal point in
omit [DecidableEq D] in
theorem room : 11 ≤ Fintype.card (Orbit G.node) :=
  (by decide : 11 ≤ 20).trans (minimal_twenty_vertices G minimal point)

variable (first : G.arity point = 5) (second : G.arity (G.edge point) = 5)

abbrev exterior := L0PentagonPairRecognition.outside (backing G minimal point)
  (markedDart G minimal point) (minimal_backed_class G minimal point)
  (minimal_cyclic_five G minimal point) (room G minimal point)
  (first_five G minimal point first) (second_five G minimal point second)

abbrev expanded := L0ExteriorConnectivity.expanded (exterior G minimal point first second)
abbrev smaller := L0SewnCircuitCount.source (exterior G minimal point first second)
abbrev outside := L0SewnCircuitCount.outside (exterior G minimal point first second)
abbrev TaitColor := Mettapedia.GraphTheory.FourColor.Color

abbrev sourceDarts := L0PentagonPairRecognition.sourceDarts (backing G minimal point)
  (markedDart G minimal point) (minimal_backed_class G minimal point)
  (minimal_cyclic_five G minimal point) (room G minimal point)
  (first_five G minimal point first) (second_five G minimal point second)

abbrev sourceVertices := L0PentagonPairRecognition.sourceVertices (backing G minimal point)
  (markedDart G minimal point) (minimal_backed_class G minimal point)
  (minimal_cyclic_five G minimal point) (room G minimal point)
  (first_five G minimal point first) (second_five G minimal point second)

theorem source_alpha (d : (expanded G minimal point first second).D) :
    sourceDarts G minimal point first second ((expanded G minimal point first second).alpha d) =
      (backing G minimal point).toRotationSystem.alpha
        (sourceDarts G minimal point first second d) :=
  L0PentagonPairRecognition.source_alpha _ _ _ _ _ _ _ d

theorem source_vertex (d : (expanded G minimal point first second).D) :
    sourceVertices G minimal point first second ((expanded G minimal point first second).vertOf d) =
      (backing G minimal point).toRotationSystem.vertOf
        (sourceDarts G minimal point first second d) :=
  L0PentagonPairRecognition.source_vertex _ _ _ _ _ _ _ d

theorem source_rotation (d : (expanded G minimal point first second).D) :
    sourceDarts G minimal point first second ((expanded G minimal point first second).rho d) =
      (backing G minimal point).toRotationSystem.rho
        (sourceDarts G minimal point first second d) :=
  L0PentagonPairRecognition.source_rotation _ _ _ _ _ _ _ d

theorem expanded_class : BridgelessSphericalCubicMapData
    (expanded G minimal point first second) :=
  L0PentagonPairRecognition.expanded_class _ _ _ _ _ _ _

theorem expanded_face_lower (d : (expanded G minimal point first second).D) :
    5 ≤ ((expanded G minimal point first second).faceOrbit d).card := by
  rw [RotationSystemExactTransport.faceOrbit_card _ _
    (sourceDarts G minimal point first second) (source_alpha G minimal point first second)
    (source_rotation G minimal point first second)]
  exact backed_face_lower G minimal point _

theorem expanded_simple : Function.Injective (expanded G minimal point first second).endpoints := by
  apply SphericalCubicEndpointSimplicity.endpoints_injective _
    (expanded_class G minimal point first second)
  intro d
  exact (by decide : 3 ≤ 5).trans (expanded_face_lower G minimal point first second d)

theorem expanded_cyclic : CyclicallyFiveEdgeConnected
    (L0ExteriorConnectivity.graph (exterior G minimal point first second)) := by
  classical
  let e := RotationSystemExactTransport.primalIso (expanded G minimal point first second)
    (backing G minimal point).toRotationSystem (sourceDarts G minimal point first second)
    (sourceVertices G minimal point first second) (source_alpha G minimal point first second)
    (source_vertex G minimal point first second)
  have original : CyclicallyFiveEdgeConnected
      (rotationPrimalGraph (backing G minimal point).toRotationSystem) := by
    rw [rotationPrimalGraph_toRotationSystem_eq]
    exact minimal_cyclic_five G minimal point
  exact (CyclicEdgeCutIso.cyclic_connectivity e 5).mpr original

theorem smaller_class : BridgelessSphericalCubicMapData
    (smaller G minimal point first second) :=
  (L0ExteriorConnectivity.smaller_geometry (exterior G minimal point first second)
    (expanded_simple G minimal point first second) (expanded_class G minimal point first second)
    (expanded_cyclic G minimal point first second)).2.1

include first second in
theorem strict_vertices :
    Fintype.card (L0PentagonPairRecognition.OutsideVertex (backing G minimal point)
      (markedDart G minimal point) ⊕ Fin 4) < Fintype.card (Orbit G.node) := by
  have count := L0PentagonPairRecognition.source_vertex_count (backing G minimal point)
    (markedDart G minimal point) (minimal_backed_class G minimal point)
    (minimal_cyclic_five G minimal point) (room G minimal point)
    (first_five G minimal point first) (second_five G minimal point second)
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

/-- Every hypothetical reference adjacent pair supplies a genuine smaller
colouring. This proves starting-field supply, not successful selection. -/
theorem smaller_coloured : RotationSystemTaitColorable
    (smaller G minimal point first second) :=
  minimal_smaller_tait G (smaller G minimal point first second) minimal point
    (smaller_class G minimal point first second) (strict_vertices G minimal point first second)

/-- Restriction retains the original smaller colouring, both whole pieces
and their common six-port equation together. -/
theorem joint_starting_field :
    ∃ C : (smaller G minimal point first second).EdgeColoring TaitColor,
      (smaller G minimal point first second).IsTaitEdgeColoring C ∧
      ∃ l r, OpenTangleClosedWitness.IsColor (exterior G minimal point first second) l ∧
        OpenTangleClosedWitness.IsColor FullereneL0Geometry.tree r ∧
        (∀ p, l (.inr p) = r (.inr p)) ∧
        ∀ d, l d = C ((smaller G minimal point first second).edgeOf
          (composeDartEquiv (.inl d))) := by
  obtain ⟨C,proper⟩ := smaller_coloured G minimal point first second
  obtain ⟨l,r,left,right,agree,read⟩ := OpenTangleClosedWitness.restrictOpen
    (exterior G minimal point first second) FullereneL0Geometry.tree (Equiv.refl _) C proper
  exact ⟨C,proper,l,r,left,right,agree,read⟩

theorem proper_exterior_exists :
    ∃ c : PortTangle.Coloring (outside G minimal point first second), IsProper c := by
  obtain ⟨_,_,l,_,left,_⟩ := joint_starting_field G minimal point first second
  exact ⟨⟨l,left.1⟩,left.2.2,fun _ _ equal different => left.2.1 equal different⟩

/-- A rim witness on the literal exterior would colour the original
reference counterexample, with all boundary choices kept jointly. -/
theorem no_rim (c : PortTangle.Coloring (outside G minimal point first second))
    (proper : IsProper c)
    (rim : Nonempty (PortTangle.Col FullereneL0ColourContract.expanded (word c))) : False := by
  obtain ⟨r⟩ := rim
  have left : OpenTangleClosedWitness.IsColor (exterior G minimal point first second)
      c.color := ⟨c.invariant,fun {d e} => proper.2 d e,proper.1⟩
  have owners (d : FullereneL0ColourContract.NewD) :
      FullereneL0Geometry.pentagons.vertOf d = FullereneL0ColourContract.expanded.vert d := by
    cases d <;> rfl
  have right : OpenTangleClosedWitness.IsColor FullereneL0Geometry.pentagons r.1.color :=
    ⟨r.1.invariant,fun {d e} equal different =>
      r.2.1.2 d e ((owners d).symm.trans (equal.trans (owners e))) different,r.2.1.1⟩
  obtain ⟨C,tait,_⟩ := OpenTangleClosedWitness.glueOpen
    (exterior G minimal point first second) FullereneL0Geometry.pentagons (Equiv.refl _)
    c.color r.1.color left right (fun p => (congrFun r.2.2 p).symm)
  obtain ⟨reconstructed,hreconstructed,_⟩ := L0PentagonPairRecognition.reassemble_colouring
    (backing G minimal point) (markedDart G minimal point)
    (minimal_backed_class G minimal point) (minimal_cyclic_five G minimal point)
    (room G minimal point) (first_five G minimal point first)
    (second_five G minimal point second) C tait
  exact (minimal_graphbacked G minimal point).notColorable ⟨reconstructed,hreconstructed⟩

/-- Every actual current exterior field of the hypothetical counterexample
avoids the finishing domain. No favourable class or matching is supplied. -/
theorem no_ready (c : PortTangle.Coloring (outside G minimal point first second))
    (proper : IsProper c) :
    ¬ L0RimCoclosure.Ready (word c) := by
  intro ready
  let O := exterior G minimal point first second
  let sphere := smaller_class G minimal point first second
  have simple := L0OriginalMinimumSupply.smaller_simple O
    (expanded_simple G minimal point first second)
    (expanded_class G minimal point first second).spherical.cubic
    (expanded_cyclic G minimal point first second)
  obtain ⟨d,_,properD,_,extension⟩ := L0RimCoclosure.physical_ready_repair
    (outside G minimal point first second) (Equiv.refl _)
    (L0AffectedClosedComponent.exteriorCubic O sphere) c proper ready
    (L0OriginalMinimumSupply.exterior_noncrossing O simple sphere c proper)
  exact no_rim G minimal point first second d properD (L0RimCoclosure.literal_rim extension)

theorem every_actual_class_trapped (c : PortTangle.Coloring (outside G minimal point first second))
    (proper : IsProper c) : ∀ last, History (outside G minimal point first second) c last →
      ¬ L0RimCoclosure.Ready (word last) := by
  intro last history
  exact no_ready G minimal point first second last
    (History.isProper _ history proper)

/-- The entire geometric and starting-field supply for the extremal
argument follows from an actual reference adjacent pair. Its escaping
exchange is not claimed to finish or to reduce the canonical area. -/
theorem reference_pair_supplies_escaping_exchange :
    let O := exterior G minimal point first second
    let base := dartOrbitFace (L0SewnCircuitCount.source O) (L0SewnCircuitCount.source O).outer
    ∃ initial : PortTangle.Coloring (L0SewnCircuitCount.outside O), IsProper initial ∧
      ∃ w : L0MinimumMarkedRegion.Witness O initial base,
        (∀ next : L0MinimumMarkedRegion.Witness O initial base, w.faces.card ≤ next.faces.card) ∧
        ∃ pair : TaitColorPair, ∃ i, ∃ active : pairActiveDart w.field pair (.inl i),
          pair ≠ .redBlue ∧
          (∀ p, ¬ KempeConnected (L0SewnCircuitCount.outside O) w.field pair (.inl i) (.inr p)) ∧
          L0ClosedCycleSourceLift.observedEdge O (.inl i) ∈
            w.full.kempeComponentSet Mettapedia.GraphTheory.FourColor.red
              Mettapedia.GraphTheory.FourColor.blue w.component ∧
          (∃ off, (circuit (L0SewnCircuitCount.outside O) w.field pair).Reach
            ((L0SewnCircuitCount.outside O).vert (.inl i)) off ∧
            ¬ L0MarkedSwitchSupport.markedVertices (L0SewnCircuitCount.outside O) w.field off) ∧
          ∃ Y : (w.full.bicoloredSubgraph pair.colors.1 pair.colors.2).ConnectedComponent,
            (∀ x, (w.full.swapOnKempeComponent pair.colors.1 pair.colors.2 Y)
              ((L0SewnCircuitCount.source O).edgeOf (composeDartEquiv x)) =
              Sum.elim (L0JointCycleSwitch.componentSwitch
                (L0SewnCircuitCount.outside O) w.field pair (.inl i) active).color
                (FullereneL0ColourContract.oldField (L0PhysicalCircuitCount.fieldWord w.after)
                  L0SewnCircuitCount.pathColors).color x) ∧
            ∃ F : Finset (OrbitFace (L0SewnCircuitCount.source O)),
              F.Nonempty ∧ base ∉ F ∧
              (∀ d, (L0SewnCircuitCount.source O).edgeOf d ∈
                w.full.kempeComponentSet pair.colors.1 pair.colors.2 Y ↔
                Separates (L0SewnCircuitCount.source O) F d) ∧ ¬ F ⊆ w.faces ∧
              Even ((L0SewnCircuitCount.source O).vertexSideEdgeBoundary
                (KempeJunctionCutParity.vertices _ w.full Mettapedia.GraphTheory.FourColor.red
                    Mettapedia.GraphTheory.FourColor.blue w.component ∩
                 KempeJunctionCutParity.vertices _ w.full pair.colors.1 pair.colors.2 Y)).card ∧
              ((L0SewnCircuitCount.source O).vertexSideEdgeBoundary
                (KempeJunctionCutParity.vertices _ w.full Mettapedia.GraphTheory.FourColor.red
                    Mettapedia.GraphTheory.FourColor.blue w.component ∩
                 KempeJunctionCutParity.vertices _ w.full
                   pair.colors.1 pair.colors.2 Y)).card ≠ 5 := by
  obtain ⟨initial,proper⟩ := proper_exterior_exists G minimal point first second
  exact ⟨initial,proper,
    L0OriginalMinimumSupply.original_trapped_class_supplies_essential_escaping_exchange
      (exterior G minimal point first second) (expanded_simple G minimal point first second)
      (expanded_class G minimal point first second) (expanded_cyclic G minimal point first second)
      initial _ proper (every_actual_class_trapped G minimal point first second initial proper)⟩

end
end FourColor.ReferenceP2Exterior
