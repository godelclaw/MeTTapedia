import Mettapedia.GraphTheory.FourColor.L0ClosedComponentSupply

/-! # The supplied boundary-free component contains a genuine cycle

Endpoint simplicity of the sewn source reflects to the exterior's
interior darts. The boundary-free component supplied by spherical parity
therefore contains a simple primal cycle in the unchanged exterior.
No facial or length claim is made.
-/

namespace Mettapedia.GraphTheory.FourColor.L0ClosedCircuitGeometry

open _root_.SimpleGraph
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePrimalKempeGraph GoertzelV24PortTangleKempeEndpoints
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure PortTangleKempeHistory
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open L0SewnCircuitCount (source outside)

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

theorem interior_endpoint_injective (injective : Function.Injective (source O).endpoints) :
    InteriorEndpointInjective (outside O) := by
  intro i j first second
  let a : (source O).D := composeDartEquiv (.inl (.inl i))
  let b : (source O).D := composeDartEquiv (.inl (.inl j))
  have atVertex : (source O).vertOf a = (source O).vertOf b := congrArg Sum.inl first
  have atOther : (source O).vertOf ((source O).alpha a) =
      (source O).vertOf ((source O).alpha b) := congrArg Sum.inl second
  have edges : (source O).edgeOf a = (source O).edgeOf b := by
    apply injective
    rw [(source O).endpoints_eq_pair_of_mem ((source O).mem_dartsOn.mpr rfl),
      (source O).endpoints_eq_pair_of_mem ((source O).mem_dartsOn.mpr rfl)]
    rw [atVertex,atOther]
  have darts : a = b := (source O).edgeOf_injOn_dartsAt ((source O).vertOf a)
    (by simp [RotationSystem.dartsAt]) (by simp [RotationSystem.dartsAt,atVertex]) edges
  exact Sum.inl.inj (Sum.inl.inj (composeDartEquiv.injective darts))

/-- Boundary-free means the whole physical component has no port. Its
cycle is produced from that component, rather than postulated as a junction. -/
theorem boundary_free_cycle (injective : Function.Injective (source O).endpoints)
    (cubic : GoertzelV24PortTangleCutParity.IsCubic (outside O))
    (c : Coloring (outside O)) (proper : IsProper c) (pair : TaitColorPair)
    (root : I ⊕ Fin 6) (active : pairActiveDart c pair root)
    (noPort : ∀ p, ¬ KempeConnected (outside O) c pair root (.inr p)) :
    ∃ walk : (primalKempeGraph (outside O) c pair).Walk
      ((outside O).vert root) ((outside O).vert root), walk.IsCycle := by
  classical
  let r : ActiveDart (outside O) c pair := ⟨root,active⟩
  have boundaryFree : componentPortDarts (outside O) c pair r = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨p,hp⟩ := (Finset.mem_filter.mp hq).2
    have reach : (activeWeb (outside O) c pair).Reachable r q.val :=
      (activeComponent (outside O) c pair r).reachable_of_mem_supp rfl q.property
    have connected := (activeWeb_reachable_iff_kempeConnected (outside O) c pair r q.val).mp reach
    exact noPort p (by simpa only [r,hp] using connected)
  exact exists_primalKempeCycle_of_boundaryFree (outside O) cubic
    (interior_endpoint_injective O injective) c proper pair r boundaryFree

/-- The class supplies the cycle and its complete shared colouring.
No loop or interior junction is a hypothesis on the initial field. -/
theorem trapped_class_supplies_cycle
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (twoSided : OrbitFacesTwoSided (source O))
    (initial : Coloring (outside O)) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O
          FullereneL0Geometry.tree (Equiv.refl _) sphere.spherical.cubic)) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last)) :
    ∃ after : Bool, ∃ c : Coloring (outside O), History (outside O) initial c ∧ IsProper c ∧
      word c = L0PhysicalCircuitCount.fieldWord after ∧
      ∃ pair root, pairActiveDart c pair root ∧
        ∃ walk : (primalKempeGraph (outside O) c pair).Walk
          ((outside O).vert root) ((outside O).vert root), walk.IsCycle := by
  obtain ⟨after,c,history,cp,shape,pair,root,active,noPort⟩ :=
    L0ClosedComponentSupply.trapped_class_supplies_closed_component
      O injective sphere twoSided initial proper noncrossing trapped
  exact ⟨after,c,history,cp,shape,pair,root,active,boundary_free_cycle O injective
    (isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O
      FullereneL0Geometry.tree (Equiv.refl _) sphere.spherical.cubic)) c cp pair root active noPort⟩

/-- The geometric consumer retains one literal full-source colouring
whose exterior is the very field carrying the supplied cycle. -/
theorem trapped_class_supplies_completed_cycle
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (twoSided : OrbitFacesTwoSided (source O))
    (initial : Coloring (outside O)) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O
          FullereneL0Geometry.tree (Equiv.refl _) sphere.spherical.cubic)) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last)) :
    ∃ after : Bool, ∃ c : Coloring (outside O), ∃ C : (source O).EdgeColoring Color,
      History (outside O) initial c ∧ IsProper c ∧ word c = L0PhysicalCircuitCount.fieldWord after ∧
      (source O).IsTaitEdgeColoring C ∧
      (∀ x, C ((source O).edgeOf (composeDartEquiv x)) =
        Sum.elim c.color (FullereneL0ColourContract.oldField
          (L0PhysicalCircuitCount.fieldWord after) L0SewnCircuitCount.pathColors).color x) ∧
      ∃ pair root, pairActiveDart c pair root ∧
        ∃ walk : (primalKempeGraph (outside O) c pair).Walk
          ((outside O).vert root) ((outside O).vert root), walk.IsCycle := by
  obtain ⟨after,c,history,cp,shape,cycle⟩ :=
    trapped_class_supplies_cycle O injective sphere twoSided initial proper noncrossing trapped
  obtain ⟨C,hC,read⟩ := L0ClosedComponentSupply.complete O c cp after shape
  exact ⟨after,c,C,history,cp,shape,hC,read,cycle⟩

end
end Mettapedia.GraphTheory.FourColor.L0ClosedCircuitGeometry
