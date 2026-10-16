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
