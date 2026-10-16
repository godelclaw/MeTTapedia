import Mettapedia.GraphTheory.FourColor.L0CanonicalExchangeLocks
import Mettapedia.GraphTheory.FourColor.PortTangleCircuitLocality

/-! # The actual vertex support of the marked red/blue switch

The selected union at port zero and its actual mate is one physical
component. Its vertex support is unchanged by that red/blue switch.
Every complete vertex star outside it keeps its original colours.
-/

namespace Mettapedia.GraphTheory.FourColor.L0MarkedSwitchSupport

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open L0CanonicalExchangeLocks PortTangleKempeHistory PortTangleCircuitMultigraph
open PortTangleCircuitLocality

noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (T : PortTangle V I (Fin 6))

def markedVertices (c : Coloring T) (v : V) : Prop :=
  (circuit T c .redBlue).Reach (T.vert (.inr 0)) v

theorem selected_inside (cubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (zero : pairActiveDart c .redBlue (.inr 0)) (x : I ⊕ Fin 6)
    (selected : selectedPhysicalComponents T c .redBlue
      {0,physicalMate T cubic c proper .redBlue 0} x) : markedVertices T c (T.vert x) := by
  obtain ⟨p,hp,_,connected⟩ := selected
  have initial : KempeConnected T c .redBlue (.inr 0) (.inr p) := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact .refl _
    · have hm := Finset.mem_singleton.mp hp
      subst p
      exact ((physicalMate_eq_iff_of_active T cubic c proper .redBlue 0 _ zero).mp rfl).2.2
  have joined := Relation.EqvGen.trans _ _ _ initial connected
  exact (dart_reach_iff T c .redBlue zero
    (pairActiveDart_of_kempeConnected T c .redBlue zero joined)).mpr joined

theorem unchanged_outside (cubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (zero : pairActiveDart c .redBlue (.inr 0)) (x : I ⊕ Fin 6)
    (outside : ¬ markedVertices T c (T.vert x)) :
    (sourceSwitch T cubic c proper false).color x = c.color x := by
  classical
  have noSelected : ¬ selectedPhysicalComponents T c .redBlue
      {0,physicalMate T cubic c proper .redBlue 0} x :=
    fun selected => outside (selected_inside T cubic c proper zero x selected)
  change (if selectedPhysicalComponents T c .redBlue
    {0,physicalMate T cubic c proper .redBlue 0} x then _ else _) = _
  exact ite_eq_right noSelected

theorem rb_activity (cubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (x : I ⊕ Fin 6) : pairActiveDart c .redBlue x ↔
      pairActiveDart (sourceSwitch T cubic c proper false) .redBlue x := by
  classical
  change pairActiveColor .redBlue (c.color x) ↔
    pairActiveColor .redBlue (if selectedPhysicalComponents T c .redBlue
      {0,physicalMate T cubic c proper .redBlue 0} x
      then Color.swap red blue (c.color x) else c.color x)
  split_ifs
  · exact (pairActiveColor_swap_iff .redBlue (c.color x)).symm
  · exact Iff.rfl

theorem rb_reach_iff (cubic : IsCubic T) (c : Coloring T) (proper : IsProper c) (v w : V) :
    (circuit T c .redBlue).Reach v w ↔
      (circuit T (sourceSwitch T cubic c proper false) .redBlue).Reach v w :=
  reach_iff_of_activity T c _ .redBlue (rb_activity T cubic c proper) v w

end
end Mettapedia.GraphTheory.FourColor.L0MarkedSwitchSupport
