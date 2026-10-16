import Mettapedia.GraphTheory.FourColor.L0ClosedCycleSourceLift
import Mettapedia.GraphTheory.FourColor.RotationKempeFaceTranslation

/-! # The supplied joint exchange on actual source faces

The same reached exterior fields reconstruct two source colourings.
Their one-component switch has an exact nonempty facial boundary set
and translates the complete source face potential on that set. The
red/blue support toggles precisely there, retaining every affected cycle.
No strict decrease of a marked region is inferred.
-/

namespace Mettapedia.GraphTheory.FourColor.L0JointFaceExchange

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle GoertzelV24PortTangleCutParity
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceOrbitIncidence GoertzelV24KauffmanParity
open PortTangleKempeHistory L0AffectedClosedComponent L0PhysicalCircuitCount
open L0SewnCircuitCount (source outside pathColors)

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem pair_valid (pair : TaitColorPair) : ValidColorPair pair.colors.1 pair.colors.2 := by
  unfold ValidColorPair
  cases pair <;> decide +kernel

attribute [local instance] Classical.propDecidable

theorem cross_pair_toggle {W E : Type} [Fintype W] [Fintype E]
    [DecidableEq W] [DecidableEq E] (RS : RotationSystem W E)
    (C : RS.EdgeColoring Color) (pair : TaitColorPair) (ne : pair ≠ .redBlue)
    (K : (C.bicoloredSubgraph pair.colors.1 pair.colors.2).ConnectedComponent) (e : E) :
    pairActiveColor .redBlue (C.swapOnKempeComponent pair.colors.1 pair.colors.2 K e) ↔
      if e ∈ C.kempeComponentSet pair.colors.1 pair.colors.2 K then
        ¬ pairActiveColor .redBlue (C e) else pairActiveColor .redBlue (C e) := by
  classical
  by_cases selected : e ∈ C.kempeComponentSet pair.colors.1 pair.colors.2 K
  · rw [ite_eq_left selected,C.swapOnKempeComponent_apply_of_mem selected]
    have active := C.mem_bicoloredSet_of_mem_kempeComponentSet selected
    cases pair
    · exact (ne rfl).elim
    · rcases active with h | h <;>
        simp [h,pairActiveColor,TaitColorPair.colors,Color.twoColor,red,blue,purple]
    · rcases active with h | h <;>
        simp [h,pairActiveColor,TaitColorPair.colors,Color.twoColor,red,blue,purple]
  · rw [ite_eq_right selected,C.swapOnKempeComponent_apply_of_not_mem selected]

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

/-- Permanent avoidance supplies the actual exchange, complete source
fields and their exact face-potential translation. The chosen base face
only fixes the complementary ambiguity of a facial boundary set. -/
theorem trapped_class_supplies_face_exchange
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (twoSided : OrbitFacesTwoSided (source O))
    (initial : Coloring (outside O)) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last))
    (base : OrbitFace (source O)) :
    ∃ after : Bool, ∃ c next : Coloring (outside O),
      History (outside O) initial c ∧ History (outside O) initial next ∧ History (outside O) c next ∧
      IsProper c ∧ IsProper next ∧ word c = fieldWord after ∧ word next = word c ∧
      ∃ pair : TaitColorPair, ∃ i : I, pair ≠ .redBlue ∧
        KempeConnected (outside O) c .redBlue (.inr 0) (.inl i) ∧
        ¬ KempeConnected (outside O) next .redBlue (.inr 0) (.inl i) ∧
        ∃ C D : (source O).EdgeColoring Color,
          (source O).IsTaitEdgeColoring C ∧ (source O).IsTaitEdgeColoring D ∧
          (∀ x, C ((source O).edgeOf (composeDartEquiv x)) =
            Sum.elim c.color (FullereneL0ColourContract.oldField (fieldWord after) pathColors).color x) ∧
          (∀ x, D ((source O).edgeOf (composeDartEquiv x)) =
            Sum.elim next.color (FullereneL0ColourContract.oldField (fieldWord after) pathColors).color x) ∧
          ∃ K : (C.bicoloredSubgraph pair.colors.1 pair.colors.2).ConnectedComponent,
            D = C.swapOnKempeComponent pair.colors.1 pair.colors.2 K ∧
            D (L0ClosedCycleSourceLift.observedEdge O (.inl i)) ≠
              C (L0ClosedCycleSourceLift.observedEdge O (.inl i)) ∧
          ∃ faces : Finset (OrbitFace (source O)), ∃ old new : OrbitFace (source O) → Color,
            faces.Nonempty ∧ base ∉ faces ∧
            (∀ d, old (dartOrbitFace (source O) d) + old (dartOrbitFace (source O) ((source O).alpha d)) =
              C ((source O).edgeOf d)) ∧
            (∀ d, new (dartOrbitFace (source O) d) + new (dartOrbitFace (source O) ((source O).alpha d)) =
              D ((source O).edgeOf d)) ∧
            (∀ face, new face = old face + if face ∈ faces then pair.colors.1 + pair.colors.2 else 0) ∧
            (∀ d, D ((source O).edgeOf d) ≠ C ((source O).edgeOf d) ↔
              ((dartOrbitFace (source O) d ∈ faces ∧ dartOrbitFace (source O) ((source O).alpha d) ∉ faces) ∨
               (dartOrbitFace (source O) d ∉ faces ∧ dartOrbitFace (source O) ((source O).alpha d) ∈ faces))) ∧
            (∀ e, pairActiveColor .redBlue (D e) ↔
              if D e ≠ C e then ¬ pairActiveColor .redBlue (C e) else pairActiveColor .redBlue (C e)) := by
  classical
  obtain ⟨after,c,cp,reached,shape,pair,i,active,ne,marked,noPort,
      nextHistory,np,nextWord,removed,C,D,hC,hD,readC,readD⟩ :=
    L0JointCycleSwitch.trapped_class_supplies_rerouting O injective sphere twoSided
      initial proper noncrossing trapped
  let next := L0JointCycleSwitch.componentSwitch (outside O) c pair (.inl i) active
  obtain ⟨K,changed,swapped⟩ := L0ClosedCycleSourceLift.closed_component_is_single_source_switch
    O c after C readC pair (.inl i) active noPort D readD
  have valid := pair_valid pair
  obtain ⟨faces,old,new,outsideBase,oldRead,newRead,translate,boundary⟩ :=
    RotationKempeFaceTranslation.source_face_translation (source O) injective sphere twoSided C hC valid K base
  rw [← swapped] at newRead
  have rootChanged : D (L0ClosedCycleSourceLift.observedEdge O (.inl i)) ≠
      C (L0ClosedCycleSourceLift.observedEdge O (.inl i)) := by
    rw [readC (.inl (.inl i)),readD (.inl (.inl i))]
    change next.color (.inl i) ≠ c.color (.inl i)
    have neColor : pair.colors.1 ≠ pair.colors.2 := valid.2.2
    rw [show next.color (.inl i) = Color.swap pair.colors.1 pair.colors.2 (c.color (.inl i)) from
      switchRegion_color_of_mem _ c pair _ _ (Relation.EqvGen.refl _)]
    rcases active with h | h
    · rw [h,Color.swap_eq_left]; exact neColor.symm
    · rw [h,Color.swap_eq_right]; exact neColor
  have nonempty : faces.Nonempty := by
    have cut := (boundary (composeDartEquiv (.inl (.inl i)))).mp
      ((changed _).mpr rootChanged)
    rcases cut with h | h
    · exact ⟨_,h.1⟩
    · exact ⟨_,h.2⟩
  refine ⟨after,c,next,reached,nextHistory,
    L0JointCycleSwitch.componentSwitch_history (outside O) c pair (.inl i) active,
    cp,np,shape,nextWord.trans shape.symm,
    pair,i,ne,marked,removed,C,D,hC,hD,readC,readD,K,swapped,rootChanged,faces,old,new,
    nonempty,outsideBase,oldRead,newRead,translate,?_,?_
    ⟩
  · intro d
    exact (changed _).symm.trans (boundary d)
  · intro e
    have toggle := cross_pair_toggle (source O) C pair ne K e
    rw [← swapped] at toggle
    simpa only [changed e] using toggle

end
end Mettapedia.GraphTheory.FourColor.L0JointFaceExchange
