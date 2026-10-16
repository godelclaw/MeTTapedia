import Mettapedia.GraphTheory.FourColor.L0BoundaryFreeComponentCount
import Mettapedia.GraphTheory.FourColor.L0MarkedSwitchSupport
import Mettapedia.GraphTheory.FourColor.L0ClosedCircuitGeometry

/-! # A permanent lock supplies a closed cross-pair component meeting the switch

The complete exterior count changes parity under the forced source
exchange. Every boundary-free component disjoint from the marked vertex
support transports unchanged. The two boundary-visible components per
pair are counted separately. Thus a closed component of a cross pair
must meet the actual red/blue chain, before or after its marked switch.

This supplies a joint interior meeting. It does not assert that switching
the supplied component unlocks the boundary or gives geometric descent.
-/

namespace Mettapedia.GraphTheory.FourColor.L0AffectedClosedComponent

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle GoertzelV24PortTangleCutParity
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary GoertzelV24PhysicalKempeNoncrossingClosure
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open L0CanonicalExchangeLocks L0PhysicalCircuitCount L0HiddenCircuitParity
open L0MarkedSwitchSupport PortTangleKempeHistory
open ComponentSupportTransport PortTangleCircuitMultigraph PortTangleCircuitLocality
open L0SewnCircuitCount (source outside)

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def exchangeField (T : PortTangle V I (Fin 6))
    (cubic : GoertzelV24PortTangleCutParity.IsCubic T)
    (c : Coloring T) (proper : IsProper c) (after : Bool) : Coloring T :=
  if after then sourceSwitch T cubic c proper false else c

variable (O : OpenTangleData V I (Fin 6))

/-- The unchanged exterior inherits its cubic stars from the source. -/
abbrev exteriorCubic (sphere : BridgelessSphericalCubicMapData (source O)) :
    GoertzelV24PortTangleCutParity.IsCubic (outside O) :=
  isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O
    FullereneL0Geometry.tree (Equiv.refl _) sphere.spherical.cubic)

theorem source_exchange_supplies_affected
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (twoSided : OrbitFacesTwoSided (source O))
    (c : Coloring (outside O)) (cp : IsProper c)
    (wordC : word c = fieldWord false)
    (matesC : ∀ pair, physicalMate (outside O)
      (exteriorCubic O sphere) c cp pair = fieldMate false pair)
    (dp : IsProper (sourceSwitch (outside O)
      (exteriorCubic O sphere) c cp false))
    (wordD : word (sourceSwitch (outside O)
      (exteriorCubic O sphere) c cp false) = fieldWord true)
    (matesD : ∀ pair, physicalMate (outside O)
      (exteriorCubic O sphere)
      (sourceSwitch (outside O) (exteriorCubic O sphere) c cp false) dp pair = fieldMate true pair) :
    ∃ after : Bool, ∃ pair : TaitColorPair, ∃ root : I ⊕ Fin 6,
      pair ≠ .redBlue ∧
      pairActiveDart (exchangeField (outside O)
        (exteriorCubic O sphere) c cp after) pair root ∧
      (∀ p, ¬ KempeConnected (outside O) (exchangeField (outside O)
        (exteriorCubic O sphere) c cp after) pair root (.inr p)) ∧
      markedVertices (outside O) c ((outside O).vert root) := by
  classical
  let T := outside O
  let cubic := isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O
    FullereneL0Geometry.tree (Equiv.refl _) sphere.spherical.cubic)
  let d := sourceSwitch T cubic c cp false
  let S := markedVertices T c
  have zeroC : pairActiveDart c .redBlue (.inr 0) := by
    change pairActiveColor .redBlue (word c 0)
    rw [wordC]
    exact .inr rfl
  have zeroD : pairActiveDart d .redBlue (.inr 0) := by
    change pairActiveColor .redBlue (word d 0)
    rw [wordD]
    exact .inl rfl
  by_contra none
  have avoidsC (pair : TaitColorPair) (v : V)
      (closed : ClosedAt (circuit T c pair) (BoundaryAt T c pair) v)
      (w : V) (path : (circuit T c pair).Reach v w) : ¬ S w := by
    intro marked
    by_cases same : pair = .redBlue
    · subst pair
      exact closed (T.vert (.inr 0)) (path.trans (GoertzelV24BoundaryEssentialGluing.Multigraph.reach_symm marked))
        ⟨0,zeroC,rfl⟩
    · have closedW : ClosedAt (circuit T c pair) (BoundaryAt T c pair) w :=
        fun u hu => closed u (path.trans hu)
      obtain ⟨root,active,based⟩ := active_at_vertex T cubic c cp pair w
      have atRoot : ClosedAt (circuit T c pair) (BoundaryAt T c pair) (T.vert root) := by
        rwa [based]
      have noPort := (closedAt_iff_no_port T c pair root active).mp atRoot
      exact none ⟨false,pair,root,same,active,noPort,by rwa [based]⟩
  have avoidsD (pair : TaitColorPair) (v : V)
      (closed : ClosedAt (circuit T d pair) (BoundaryAt T d pair) v)
      (w : V) (path : (circuit T d pair).Reach v w) : ¬ S w := by
    intro marked
    by_cases same : pair = .redBlue
    · subst pair
      have markedD := (rb_reach_iff T cubic c cp (T.vert (.inr 0)) w).mp marked
      exact closed (T.vert (.inr 0)) (path.trans (GoertzelV24BoundaryEssentialGluing.Multigraph.reach_symm markedD))
        ⟨0,zeroD,rfl⟩
    · have closedW : ClosedAt (circuit T d pair) (BoundaryAt T d pair) w :=
        fun u hu => closed u (path.trans hu)
      obtain ⟨root,active,based⟩ := active_at_vertex T cubic d dp pair w
      have atRoot : ClosedAt (circuit T d pair) (BoundaryAt T d pair) (T.vert root) := by
        rwa [based]
      have noPort := (closedAt_iff_no_port T d pair root active).mp atRoot
      exact none ⟨true,pair,root,same,active,noPort,by rwa [based]⟩
  have unchanged := unchanged_outside T cubic c cp zeroC
  have equal (pair : Fin 3) : exteriorCount T c (pairOf pair) = exteriorCount T d (pairOf pair) := by
    have hidden := PortTangleCircuitLocality.closed_count_eq T c d S unchanged (pairOf pair)
      (avoidsC (pairOf pair)) (avoidsD (pairOf pair))
    have before := L0BoundaryFreeComponentCount.count_with_closed T c false cubic cp wordC matesC pair
    have after := L0BoundaryFreeComponentCount.count_with_closed T d true cubic dp wordD matesD pair
    omega
  have h0 := equal 0
  have h1 := equal 1
  have h2 := equal 2
  change exteriorCount T c .redBlue = exteriorCount T d .redBlue at h0
  change exteriorCount T c .redPurple = exteriorCount T d .redPurple at h1
  change exteriorCount T c .bluePurple = exteriorCount T d .bluePurple at h2
  have total : exteriorTotal T d = exteriorTotal T c := by
    unfold exteriorTotal
    rw [h0,h1,h2]
  exact exterior_parity_changes O injective sphere twoSided c d cp dp wordC wordD matesC matesD
    (L0ClosedComponentSupply.source_switch_pointwise O cubic c cp) (congrArg (fun n => n % 2) total)

/-- Permanent avoidance supplies the common source, the actual marked
exchange and a boundary-free cross-pair component at their shared support. -/
theorem trapped_class_supplies_affected_closed_component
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
        History (outside O) initial (exchangeField (outside O)
          (exteriorCubic O sphere) c cp after) ∧
        IsProper (exchangeField (outside O)
          (exteriorCubic O sphere) c cp after) ∧
        word (exchangeField (outside O)
          (exteriorCubic O sphere) c cp after) = fieldWord after ∧
        ∃ pair root, pair ≠ .redBlue ∧
          pairActiveDart (exchangeField (outside O)
            (exteriorCubic O sphere) c cp after) pair root ∧
          (∀ p, ¬ KempeConnected (outside O) (exchangeField (outside O)
            (exteriorCubic O sphere) c cp after) pair root (.inr p)) ∧
          markedVertices (outside O) c ((outside O).vert root) := by
  let cubic := isCubic_ofOpenTangleData O (OpenTangleVertexReflection.exterior_isCubic O
    FullereneL0Geometry.tree (Equiv.refl _) sphere.spherical.cubic)
  obtain ⟨c,cp,history,shape,_,mates,branches⟩ :=
    trapped_class_supplies_exchange_locks (outside O) cubic initial proper noncrossing trapped
  obtain ⟨dp,exchange,wordD,matesD⟩ := branches false
  obtain ⟨after,pair,root,ne,active,noPort,marked⟩ :=
    source_exchange_supplies_affected O injective sphere twoSided c cp shape mates dp wordD matesD
  refine ⟨c,cp,history,shape,after,?_,?_,?_,pair,root,ne,active,noPort,marked⟩
  · cases after
    · exact history
    · exact History.trans (outside O) history exchange
  · cases after
    · exact cp
    · exact dp
  · cases after
    · exact shape
    · exact wordD

end
end Mettapedia.GraphTheory.FourColor.L0AffectedClosedComponent
