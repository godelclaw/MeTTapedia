import Mettapedia.GraphTheory.FourColor.L0PhysicalCircuitCount
import Mettapedia.GraphTheory.FourColor.RotationCircuitComponents
import Mettapedia.GraphTheory.FourColor.OpenTangleClosedWitness
import Mettapedia.GraphTheory.FourColor.FullereneL0Geometry

/-! # Source circuit counts on the literal sewn rotation system

This adapter identifies the selected edges of the genuine source map with
the exterior's active interior edges, the path's two active edges, and the
four active seam edges. Both sides read the same complete colouring.
-/

namespace Mettapedia.GraphTheory.FourColor.L0SewnCircuitCount

open Color FullereneL0ColourContract FullereneL0Geometry L0PathCircuitCount L0PhysicalCircuitCount
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24BoundaryEssentialGluing GoertzelV24BoundaryEssentialGluing.Multigraph
open BoundarySmallCutViability GoertzelV24KauffmanParity

noncomputable section
set_option backward.isDefEq.respectTransparency false

def pathColors : Fin 3 → Color := ![purple,blue,red]

private theorem active_path_edge : ∀ pair e,
    pairActiveColor (pairOf pair) (pathColors e) ↔ ∃ k, activeEdge pair k = e := by
  unfold pairActiveColor Color.twoColor
  decide +kernel

private theorem path_start : ∀ pair k,
    old.vert (.inl (activeEdge pair k,false)) = (pathPair pair).fst k := by decide +kernel

private theorem path_end : ∀ pair k,
    old.vert (.inl (activeEdge pair k,true)) = (pathPair pair).snd k := by decide +kernel

private theorem pair_genuine : ∀ pair : Fin 3,
    (pairOf pair).colors.1 ≠ 0 ∧ (pairOf pair).colors.2 ≠ 0 ∧
      (pairOf pair).colors.1 ≠ (pairOf pair).colors.2 := by decide +kernel

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

abbrev source := O.composeRotationSystem tree (Equiv.refl (Fin 6))
abbrev outside := ofOpenTangleData O

variable (c : Coloring (outside O)) (after : Bool)
  (C : (source O).EdgeColoring Color)
  (read : ∀ d, C ((source O).edgeOf (composeDartEquiv d)) =
    Sum.elim c.color (oldField (fieldWord after) pathColors).color d)

include read in
theorem selected_steps (shape : word c = fieldWord after) (pair : Fin 3) (u v : V ⊕ Fin 4) :
    (RotationCircuitComponents.selected (source O) C
      (pairOf pair).colors.1 (pairOf pair).colors.2).Step u v ↔
      (sourceGraph (outside O) c after pair).Step u v := by
  rw [RotationCircuitComponents.step_iff]
  constructor
  · rintro ⟨d,hd,hu,hv⟩
    obtain ⟨x,rfl⟩ := composeDartEquiv.surjective d
    rw [read] at hd
    rcases x with (i | p) | (⟨e,b⟩ | p)
    · refine ⟨.inl ⟨i,hd⟩,not_false,.inl ⟨?_,?_⟩⟩
      · exact hu
      · exact hv
    · have active : pairActiveColor (pairOf pair) (fieldWord after p) := by
        change pairActiveColor (pairOf pair) (word c p) at hd
        rwa [shape] at hd
      obtain ⟨q,rfl⟩ := active_port_complete after pair p active
      exact ⟨.inr (.inr q),not_false,.inl ⟨hu,hv⟩⟩
    · change pairActiveColor (pairOf pair) (pathColors e) at hd
      obtain ⟨k,rfl⟩ := (active_path_edge pair e).mp hd
      cases b
      · refine ⟨.inr (.inl k),not_false,.inl ⟨?_,?_⟩⟩
        · exact (congrArg Sum.inr (path_start pair k)).symm.trans hu
        · exact (congrArg Sum.inr (path_end pair k)).symm.trans hv
      · refine ⟨.inr (.inl k),not_false,.inr ⟨?_,?_⟩⟩
        · exact (congrArg Sum.inr (path_start pair k)).symm.trans hv
        · exact (congrArg Sum.inr (path_end pair k)).symm.trans hu
    · change pairActiveColor (pairOf pair) (fieldWord after p) at hd
      obtain ⟨q,rfl⟩ := active_port_complete after pair p hd
      exact ⟨.inr (.inr q),not_false,.inr ⟨hv,hu⟩⟩
  · rintro ⟨edge,_,ends⟩
    suffices step : ∃ d : (source O).D,
        (C ((source O).edgeOf d) = (pairOf pair).colors.1 ∨
          C ((source O).edgeOf d) = (pairOf pair).colors.2) ∧
        (source O).vertOf d = (sourceGraph (outside O) c after pair).fst edge ∧
        (source O).vertOf ((source O).alpha d) =
          (sourceGraph (outside O) c after pair).snd edge by
      obtain ⟨d,hd,hf,hs⟩ := step
      rcases ends with ⟨hu,hv⟩ | ⟨hu,hv⟩
      · exact ⟨d,hd,hf.trans hu,hs.trans hv⟩
      · refine ⟨(source O).alpha d,?_,hs.trans hv,?_⟩
        · simpa only [(source O).edge_alpha] using hd
        · simpa only [(source O).alpha_involutive] using hf.trans hu
    rcases edge with ⟨i,active⟩ | k | p
    · refine ⟨composeDartEquiv (.inl (.inl i)),?_,rfl,rfl⟩
      rw [read]
      exact active
    · refine ⟨composeDartEquiv (.inr (.inl (activeEdge pair k,false))),?_,?_,?_⟩
      · rw [read]
        change pairActiveColor (pairOf pair) (pathColors (activeEdge pair k))
        exact (active_path_edge pair _).mpr ⟨k,rfl⟩
      · exact congrArg Sum.inr (path_start pair k)
      · exact congrArg Sum.inr (path_end pair k)
    · refine ⟨composeDartEquiv (.inl (.inr (L0PathCircuitCount.activePort after pair p))),?_,rfl,rfl⟩
      rw [read]
      change pairActiveColor (pairOf pair) (word c (L0PathCircuitCount.activePort after pair p))
      rw [shape]
      exact active_port after pair p

include read in
/-- The graph count is the source colouring's genuine Kempe-component
count, including all closed exterior circuits. -/
theorem source_count (cubic : (source O).IsCubic) (proper : (source O).IsTaitEdgeColoring C)
    (shape : word c = fieldWord after) (pair : Fin 3) :
    bicoloredComponentCount C (pairOf pair).colors.1 (pairOf pair).colors.2 =
      Nat.card (Quotient (componentSetoid (sourceGraph (outside O) c after pair))) :=
  RotationCircuitComponents.count_eq_of_step_iff (source O) C _ _
    (sourceGraph (outside O) c after pair) (selected_steps O c after C read shape pair)
    (RotationCircuitComponents.selected_incident (source O) C _ _ cubic proper
      (pair_genuine pair).1 (pair_genuine pair).2.1 (pair_genuine pair).2.2)

end
end Mettapedia.GraphTheory.FourColor.L0SewnCircuitCount
