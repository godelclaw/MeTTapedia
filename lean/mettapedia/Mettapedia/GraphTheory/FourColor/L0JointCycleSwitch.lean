import Mettapedia.GraphTheory.FourColor.L0JointCycleSupply

/-! # Switching the supplied closed cross-pair cycle

The switch uses one actual current component. It fixes every port and
removes the supplied shared dart from the marked red/blue component.
Both complete fields reconstruct with the same path-edge colours.
Component change is not a claim of shorter length or geometric descent.
-/

namespace Mettapedia.GraphTheory.FourColor.L0JointCycleSwitch

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
open GoertzelV24OpenTangleComposition GoertzelV24PhysicalKempeNoncrossingClosure
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open L0AffectedClosedComponent L0PhysicalCircuitCount
open L0SewnCircuitCount (source outside pathColors)

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V I P : Type}

/-- Switch precisely the component through the given active dart. -/
def componentSwitch (T : PortTangle V I P) (c : Coloring T)
    (pair : TaitColorPair) (root : I ⊕ P) (active : pairActiveDart c pair root) :
    Coloring T := by
  classical
  exact switchRegion T c pair (KempeConnected T c pair root)
    (component_kempeRegion T c pair root active)

theorem componentSwitch_history (T : PortTangle V I P) (c : Coloring T)
    (pair : TaitColorPair) (root : I ⊕ P) (active : pairActiveDart c pair root) :
    History T c (componentSwitch T c pair root active) := by
  classical
  exact .step (.nil c) pair _ (component_kempeRegion T c pair root active)

theorem componentSwitch_boundary (T : PortTangle V I P) (c : Coloring T)
    (pair : TaitColorPair) (root : I ⊕ P) (active : pairActiveDart c pair root)
    (noPort : ∀ p, ¬ KempeConnected T c pair root (.inr p)) :
    word (componentSwitch T c pair root active) = word c := by
  classical
  funext p
  exact switchRegion_color_of_not_mem T c pair _ _ (noPort p)

/-- Switching a component preserves the whole active set of its own pair. -/
theorem componentSwitch_activity (T : PortTangle V I P) (c : Coloring T)
    (pair : TaitColorPair) (root : I ⊕ P) (active : pairActiveDart c pair root)
    (x : I ⊕ P) :
    pairActiveDart c pair x ↔ pairActiveDart (componentSwitch T c pair root active) pair x := by
  classical
  change pairActiveColor pair (c.color x) ↔ pairActiveColor pair
    (if KempeConnected T c pair root x then Color.swap pair.colors.1 pair.colors.2 (c.color x)
      else c.color x)
  split_ifs
  · exact (pairActiveColor_swap_iff pair (c.color x)).symm
  · exact Iff.rfl

private theorem cross_swap_leaves_redBlue (pair : TaitColorPair) (ne : pair ≠ .redBlue)
    (x : Color) (cross : pairActiveColor pair x) (rb : pairActiveColor .redBlue x) :
    ¬ pairActiveColor .redBlue (Color.swap pair.colors.1 pair.colors.2 x) := by
  cases pair
  · exact (ne rfl).elim
  · rcases rb with h | h
    · simp [h,pairActiveColor,TaitColorPair.colors,Color.twoColor,Color.swap,red,blue,purple]
    · simp [pairActiveColor,TaitColorPair.colors,Color.twoColor,h,red,blue,purple] at cross
  · rcases rb with h | h
    · simp [pairActiveColor,TaitColorPair.colors,Color.twoColor,h,red,blue,purple] at cross
    · simp [h,pairActiveColor,TaitColorPair.colors,Color.twoColor,Color.swap,red,blue,purple]

/-- The shared dart is removed from the marked component, although other
new darts may enter that component. -/
theorem shared_dart_removed (T : PortTangle V I P) (c : Coloring T)
    (pair : TaitColorPair) (ne : pair ≠ .redBlue) (root : I ⊕ P)
    (active : pairActiveDart c pair root) (rb : pairActiveDart c .redBlue root)
    (noPort : ∀ p, ¬ KempeConnected T c pair root (.inr p))
    (p : P) (portActive : pairActiveDart c .redBlue (.inr p)) :
    ¬ KempeConnected T (componentSwitch T c pair root active) .redBlue (.inr p) root := by
  classical
  have inactive : ¬ pairActiveDart (componentSwitch T c pair root active) .redBlue root := by
    change ¬ pairActiveColor .redBlue _
    rw [show (componentSwitch T c pair root active).color root =
      Color.swap pair.colors.1 pair.colors.2 (c.color root) from
      switchRegion_color_of_mem T c pair _ _ (Relation.EqvGen.refl root)]
    exact cross_swap_leaves_redBlue pair ne _ active rb
  have activePort : pairActiveDart (componentSwitch T c pair root active) .redBlue (.inr p) := by
    change pairActiveColor .redBlue (word (componentSwitch T c pair root active) p)
    rw [componentSwitch_boundary T c pair root active noPort]
    exact portActive
  exact fun connected => inactive (pairActiveDart_of_kempeConnected T _ .redBlue activePort connected)

/-- A shared cross-pair edge leaves the marked component, but another
edge of that same switched cycle necessarily enters it. The new meeting
is in the actual current field, with no planarity or size bound assumed. -/
theorem shared_dart_replaced [Fintype V] [Fintype I] [Fintype P]
    [DecidableEq V] [DecidableEq I] [DecidableEq P]
    (T : PortTangle V I P) (cubic : GoertzelV24PortTangleCutParity.IsCubic T)
    (c : Coloring T) (proper : IsProper c)
    (pair : TaitColorPair) (cross : pair ≠ .redBlue) (root : I ⊕ P)
    (active : pairActiveDart c pair root)
    (noPort : ∀ p, ¬ KempeConnected T c pair root (.inr p))
    (p : P) (portActive : pairActiveDart c .redBlue (.inr p))
    (meeting : KempeConnected T c .redBlue (.inr p) root) :
    ∃ x : I ⊕ P,
      KempeConnected T c pair root x ∧
      KempeConnected T (componentSwitch T c pair root active) pair root x ∧
      KempeConnected T (componentSwitch T c pair root active) .redBlue (.inr p) x ∧
      ¬ pairActiveDart c .redBlue x := by
  classical
  let next := componentSwitch T c pair root active
  let S := fun v => (PortTangleCircuitMultigraph.circuit T c pair).Reach (T.vert root) v
  have unchanged : ∀ x, ¬ S (T.vert x) → next.color x = c.color x := by
    intro x outside
    have notSelected : ¬ KempeConnected T c pair root x := by
      intro selected
      have hx := pairActiveDart_of_kempeConnected T c pair active selected
      exact outside ((PortTangleCircuitMultigraph.dart_reach_iff T c pair active hx).mpr selected)
    exact switchRegion_color_of_not_mem T c pair _ _ notSelected
  have oldRootActive := pairActiveDart_of_kempeConnected T c .redBlue portActive meeting
  have oldMeeting : (PortTangleCircuitMultigraph.circuit T c .redBlue).Reach
      (T.vert (.inr p)) (T.vert root) :=
    (PortTangleCircuitMultigraph.dart_reach_iff T c .redBlue portActive oldRootActive).mpr meeting
  obtain ⟨v,newMeeting,inS⟩ :=
    (ComponentSupportTransport.meets_region_iff _ _ S (T.vert (.inr p))
      (PortTangleCircuitLocality.local_steps T c next S unchanged .redBlue)).mp
        ⟨T.vert root,oldMeeting,.refl⟩
  have nextProper : IsProper next :=
    History.isProper T (componentSwitch_history T c pair root active) proper
  obtain ⟨x,based,pairNext,rbNext⟩ :=
    PortTangleCircuitLocality.exists_shared_dart T cubic next nextProper pair .redBlue v
  have pairOld := (componentSwitch_activity T c pair root active x).mpr pairNext
  have oldPath : (PortTangleCircuitMultigraph.circuit T c pair).Reach
      (T.vert root) (T.vert x) := by rwa [based]
  have oldSelected := (PortTangleCircuitMultigraph.dart_reach_iff T c pair active pairOld).mp oldPath
  have activeNext := (componentSwitch_activity T c pair root active root).mp active
  have newPath := (PortTangleCircuitLocality.reach_iff_of_activity T c next pair
    (componentSwitch_activity T c pair root active) _ _).mp oldPath
  have newSelected :=
    (PortTangleCircuitMultigraph.dart_reach_iff T next pair activeNext pairNext).mp newPath
  have portNext : pairActiveDart next .redBlue (.inr p) := by
    change pairActiveColor .redBlue (word next p)
    rw [componentSwitch_boundary T c pair root active noPort]
    exact portActive
  have rbPath : (PortTangleCircuitMultigraph.circuit T next .redBlue).Reach
      (T.vert (.inr p)) (T.vert x) := by rwa [based]
  refine ⟨x,oldSelected,newSelected,
    (PortTangleCircuitMultigraph.dart_reach_iff T next .redBlue portNext rbNext).mp rbPath,?_⟩
  intro oldRB
  have removed := cross_swap_leaves_redBlue pair cross (c.color x) pairOld oldRB
  have changed : next.color x = Color.swap pair.colors.1 pair.colors.2 (c.color x) :=
    switchRegion_color_of_mem T c pair _ _ oldSelected
  exact removed (changed ▸ rbNext)

variable [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

/-- Permanent avoidance independently supplies the cycle and its actual
boundary-neutral rerouting, with compatible complete source witnesses. -/
theorem trapped_class_supplies_rerouting
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (twoSided : OrbitFacesTwoSided (source O))
    (initial : Coloring (outside O)) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last)) :
    ∃ after : Bool, ∃ c : Coloring (outside O), ∃ _cp : IsProper c,
      History (outside O) initial c ∧ word c = fieldWord after ∧
      ∃ pair : TaitColorPair, ∃ i : I, ∃ active : pairActiveDart c pair (.inl i),
        pair ≠ .redBlue ∧
        KempeConnected (outside O) c .redBlue (.inr 0) (.inl i) ∧
        (∀ p, ¬ KempeConnected (outside O) c pair (.inl i) (.inr p)) ∧
        let next := componentSwitch (outside O) c pair (.inl i) active
        History (outside O) initial next ∧ IsProper next ∧ word next = fieldWord after ∧
        ¬ KempeConnected (outside O) next .redBlue (.inr 0) (.inl i) ∧
        ∃ C D : (source O).EdgeColoring Color,
          (source O).IsTaitEdgeColoring C ∧ (source O).IsTaitEdgeColoring D ∧
          (∀ x, C ((source O).edgeOf (composeDartEquiv x)) =
            Sum.elim c.color (FullereneL0ColourContract.oldField
              (fieldWord after) pathColors).color x) ∧
          (∀ x, D ((source O).edgeOf (composeDartEquiv x)) =
            Sum.elim next.color (FullereneL0ColourContract.oldField
              (fieldWord after) pathColors).color x) := by
  obtain ⟨base,bp,_,_,after,C,reached,cp,shape,hC,read,pair,i,ne,active,rb,marked,noPort,_⟩ :=
    L0JointCycleSupply.trapped_class_supplies_joint_cycle O injective sphere twoSided
      initial proper noncrossing trapped
  let c := exchangeField (outside O) (exteriorCubic O sphere) base bp after
  let next := componentSwitch (outside O) c pair (.inl i) active
  have nextHistory := History.trans (outside O) reached
    (componentSwitch_history (outside O) c pair (.inl i) active)
  have np := History.isProper (outside O) nextHistory proper
  have nextWord : word next = fieldWord after :=
    (componentSwitch_boundary (outside O) c pair (.inl i) active noPort).trans shape
  have zero : pairActiveDart c .redBlue (.inr 0) := by
    change pairActiveColor .redBlue (word c 0)
    rw [shape]
    cases after
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨D,hD,readD⟩ := L0ClosedComponentSupply.complete O next np after nextWord
  exact ⟨after,c,cp,reached,shape,pair,i,active,ne,marked,noPort,
    nextHistory,np,nextWord,shared_dart_removed (outside O) c pair ne (.inl i)
      active rb noPort 0 zero,C,D,hC,hD,read,readD⟩

end
end Mettapedia.GraphTheory.FourColor.L0JointCycleSwitch
