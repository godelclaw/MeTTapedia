import Mettapedia.GraphTheory.FourColor.RefinedCapTerminalTransfer

/-!
# Native colouring of the actual phase-shortened refined map

The two cap witnesses and the tube history are sewn along their original
ordered darts. Every retained exterior colour reads back from the same
actual sewn colouring. No terminal colouring is supplied as an input.
Geometric recognition still takes the source short-face hypothesis.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedCapTerminalColouring

open RefinedIcosahedralBelt RefinedIcosahedralRow RefinedIcosahedralSeam
open RefinedBeltExterior RefinedCapExteriorColouring RefinedCapLayerColouring
open RefinedCapTerminalTransfer GoertzelV24OpenTangleComposition ZigzagRing
open GoertzelV24RotationCutDartDecomposition GoertzelV24TwoEdgeCutMinimality
open TubeSlab SerialTangleSmallCutTransfer
open Fin.NatCast

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype
variable {k : ℕ} [NeZero k]

local instance (priority := 2000) {A B : Type} [DecidableEq A] [DecidableEq B] :
    DecidableEq (A ⊕ B) := @instDecidableEqSum A B _ _

section Actual
variable (S : CompleteSlab k) (rotation : S.RotationCompatible)
  (input : ∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1)

def exteriorColour (c : SideColoring (map k) S.outsideKeep)
    (d : InternalDart (map k) S.outsideKeep ⊕ BoundaryDart (map k) S.outsideKeep) : Color :=
  c.color ((retainedDartEquivInternalSumBoundary (map k) S.outsideKeep).symm d)

theorem exteriorColour_isColor (c : SideColoring (map k) S.outsideKeep) :
    OpenTangleClosedWitness.IsColor S.exterior (exteriorColour S c) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    exact c.alpha_internal i.1 i.2
  · intro d e same different
    apply c.proper
    · have vertex (x : InternalDart (map k) S.outsideKeep ⊕
          BoundaryDart (map k) S.outsideKeep) :
          (map k).vertOf ((retainedDartEquivInternalSumBoundary
            (map k) S.outsideKeep).symm x).1 = (S.exterior.vertOf x).1 := by
        cases x <;> rfl
      rw [vertex,vertex]
      exact congrArg Subtype.val same
    · exact fun eq => different
        ((retainedDartEquivInternalSumBoundary (map k) S.outsideKeep).symm.injective eq)
  · intro d
    exact c.ne_zero _

/-- The exact cap choices and their common tube witness colour the actual
sewn map, preserving the colour of every retained exterior dart. -/
theorem native_terminal (p : Fin k) (n : ℕ) :
    ∃ cn cs : Color, ∃ hn : NonRed cn, ∃ hs : NonRed cs,
      ∃ c : (phaseClosed (5*k) S.exterior S.outsideBoundaryEquiv.symm
        (p.val : Fin (5*k)) n).EdgeColoring Color,
      (phaseClosed (5*k) S.exterior S.outsideBoundaryEquiv.symm
        (p.val : Fin (5*k)) n).IsTaitEdgeColoring c ∧
      ∀ d, c ((phaseClosed (5*k) S.exterior S.outsideBoundaryEquiv.symm
        (p.val : Fin (5*k)) n).edgeOf (composeDartEquiv (.inl d))) =
        exteriorColour S (actualExterior S rotation input
          0 (Cell.reverse p).val cn cs hn hs) d := by
  obtain ⟨cn,cs,hn,hs,r,hr,left,right⟩ := compatible_words S rotation input p n
  let caps := actualExterior S rotation input 0 (Cell.reverse p).val cn cs hn hs
  have matchPorts : ∀ b, exteriorColour S caps (.inr b) =
      r (.inr (S.outsideBoundaryEquiv.symm b)) := by
    intro b
    obtain ⟨q,rfl⟩ := S.outsideBoundaryEquiv.surjective b
    rw [Equiv.symm_apply_apply]
    cases q with
    | inl i => exact (congrFun left i).symm
    | inr i => exact (congrFun right i).symm
  obtain ⟨c,hc,read⟩ := OpenTangleClosedWitness.glue S.exterior
    (phasedTube (5*k) (p.val : Fin (5*k)) n) S.outsideBoundaryEquiv.symm
    (exteriorColour S caps) r (exteriorColour_isColor S caps) hr matchPorts
  exact ⟨cn,cs,hn,hs,c,hc,read⟩

include rotation input in
theorem terminal_colourable (p : Fin k) (n : ℕ) :
    RotationSystemTaitColorable (phaseClosed (5*k) S.exterior S.outsideBoundaryEquiv.symm
      (p.val : Fin (5*k)) n) := by
  obtain ⟨cn,cs,hn,hs,c,hc,_⟩ := native_terminal S rotation input p n
  exact ⟨c,hc⟩

end Actual

/-- A length equality transports the same native terminal witness; it does
not replace the original exterior or choose another seam. -/
theorem terminal_of_height (h : ℕ) (height : h = k-1)
    (S : TubeSlab.SlabOf (map k) (tube (5*k) h).data north)
    (rotation : S.RotationCompatible)
    (input : ∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1)
    (p : Fin k) (n : ℕ) :
    RotationSystemTaitColorable (phaseClosed (5*k) S.exterior S.outsideBoundaryEquiv.symm
      (p.val : Fin (5*k)) n) := by
  subst h
  exact terminal_colourable S rotation input p n

/-- Facial recognition supplies the actual exterior; its terminal colours
are derived from the cap construction, rather than assumed. -/
theorem supplied_terminal (short : ShortFaces (k := k)) :
    ∃ S : CompleteSlab k, S.RotationCompatible ∧
      (∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1) ∧
      ∀ (p : Fin k) (n : ℕ), RotationSystemTaitColorable
        (phaseClosed (5*k) S.exterior S.outsideBoundaryEquiv.symm
          (p.val : Fin (5*k)) n) := by
  obtain ⟨S,rotation,input⟩ := RefinedIcosahedralContinuation.literal_belt short
  exact ⟨S,rotation,input,terminal_colourable S rotation input⟩

end
end Mettapedia.GraphTheory.FourColor.RefinedCapTerminalColouring
