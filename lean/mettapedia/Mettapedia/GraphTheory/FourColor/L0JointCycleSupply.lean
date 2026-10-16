import Mettapedia.GraphTheory.FourColor.L0AffectedClosedComponent

/-! # A supplied joint interior cycle with one complete source colouring

The closed cross-pair component and marked red/blue component share an
actual interior dart, not merely a port observation or vertex label.
The same reached proper field supplies its cycle and a literal colouring
of the original full source. A useful exchange and geometric descent
remain separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.L0JointCycleSupply

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle GoertzelV24PortTangleCutParity
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTanglePrimalKempeGraph
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open PortTangleCircuitMultigraph PortTangleCircuitLocality PortTangleKempeHistory
open L0AffectedClosedComponent L0MarkedSwitchSupport L0PhysicalCircuitCount
open L0SewnCircuitCount (source outside pathColors)

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- Complete cubic stars turn the supplied meeting into one shared
interior edge of the two actual current components. -/
theorem shared_interior_dart (T : PortTangle V I (Fin 6))
    (cubic : GoertzelV24PortTangleCutParity.IsCubic T)
    (c : Coloring T) (proper : IsProper c) (pair : TaitColorPair)
    (root : I ⊕ Fin 6) (active : pairActiveDart c pair root)
    (noPort : ∀ p, ¬ KempeConnected T c pair root (.inr p))
    (zero : pairActiveDart c .redBlue (.inr 0))
    (marked : (circuit T c .redBlue).Reach (T.vert (.inr 0)) (T.vert root)) :
    ∃ i : I, pairActiveDart c pair (.inl i) ∧ pairActiveDart c .redBlue (.inl i) ∧
      KempeConnected T c .redBlue (.inr 0) (.inl i) ∧
      ∀ p, ¬ KempeConnected T c pair (.inl i) (.inr p) := by
  obtain ⟨x,based,pairActive,rbActive⟩ := exists_shared_dart T cubic c proper pair .redBlue (T.vert root)
  have inCross : KempeConnected T c pair root x :=
    kempeConnected_of_active_of_vert_eq T c pair active pairActive based.symm
  have boundaryFree (p) : ¬ KempeConnected T c pair x (.inr p) :=
    fun connected => noPort p (Relation.EqvGen.trans _ _ _ inCross connected)
  have inMarked : KempeConnected T c .redBlue (.inr 0) x := by
    apply (dart_reach_iff T c .redBlue zero rbActive).mp
    rwa [based]
  rcases x with i | p
  · exact ⟨i,pairActive,rbActive,inMarked,boundaryFree⟩
  · exact (boundaryFree p (.refl _)).elim

variable (O : OpenTangleData V I (Fin 6))

/-- A permanently avoiding class supplies an actual joint interior dart,
its closed cross-pair cycle and one compatible full-source colouring. -/
theorem trapped_class_supplies_joint_cycle
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (twoSided : OrbitFacesTwoSided (source O))
    (initial : Coloring (outside O)) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last)) :
    ∃ c : Coloring (outside O), ∃ cp : IsProper c,
      History (outside O) initial c ∧ word c = fieldWord false ∧
      ∃ after : Bool,
        let field := exchangeField (outside O) (exteriorCubic O sphere) c cp after
        ∃ C : (source O).EdgeColoring Color,
          History (outside O) initial field ∧ IsProper field ∧ word field = fieldWord after ∧
          (source O).IsTaitEdgeColoring C ∧
          (∀ x, C ((source O).edgeOf (composeDartEquiv x)) =
            Sum.elim field.color (FullereneL0ColourContract.oldField
              (fieldWord after) pathColors).color x) ∧
          ∃ pair : TaitColorPair, ∃ i : I, pair ≠ .redBlue ∧
            pairActiveDart field pair (.inl i) ∧ pairActiveDart field .redBlue (.inl i) ∧
            KempeConnected (outside O) field .redBlue (.inr 0) (.inl i) ∧
            (∀ p, ¬ KempeConnected (outside O) field pair (.inl i) (.inr p)) ∧
            ∃ walk : (primalKempeGraph (outside O) field pair).Walk
              ((outside O).vert (.inl i)) ((outside O).vert (.inl i)), walk.IsCycle := by
  obtain ⟨c,cp,history,shape,after,reached,fp,observed,pair,root,ne,active,noPort,marked⟩ :=
    trapped_class_supplies_affected_closed_component O injective sphere twoSided
      initial proper noncrossing trapped
  let field := exchangeField (outside O) (exteriorCubic O sphere) c cp after
  have zero : pairActiveDart field .redBlue (.inr 0) := by
    change pairActiveColor .redBlue (word field 0)
    rw [observed]
    cases after
    · exact .inr rfl
    · exact .inl rfl
  have markedNow : (circuit (outside O) field .redBlue).Reach
      ((outside O).vert (.inr 0)) ((outside O).vert root) := by
    cases after
    · exact marked
    · exact (rb_reach_iff (outside O) (exteriorCubic O sphere) c cp _ _).mp marked
  obtain ⟨i,pairActive,rbActive,inMarked,boundaryFree⟩ :=
    shared_interior_dart (outside O) (exteriorCubic O sphere) field fp pair root active noPort zero markedNow
  obtain ⟨C,hC,read⟩ := L0ClosedComponentSupply.complete O field fp after observed
  have cycle := L0ClosedCircuitGeometry.boundary_free_cycle O injective (exteriorCubic O sphere)
    field fp pair (.inl i) pairActive boundaryFree
  exact ⟨c,cp,history,shape,after,C,reached,fp,observed,hC,read,
    pair,i,ne,pairActive,rbActive,inMarked,boundaryFree,cycle⟩

end
end Mettapedia.GraphTheory.FourColor.L0JointCycleSupply
