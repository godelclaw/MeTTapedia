import MettapediaFourColor.StripPuncturedExtension
import Mettapedia.GraphTheory.Kempe.HomProjection
import Mettapedia.GraphTheory.FourColor.KempeChainCertificate

/-!
# Recolouring with an actual joint strip witness

The observing exterior and the retained source read the same ordered ports
of a coloured partial ambient map. A switch in that joint map restricts to
a history of actual exterior switches and updates the source witness. The
same law applies to every set of omitted core vertices and every finite
joint history. A projected component may split, so source feasibility is
asserted at joint-update endpoints, not after each projected switch.

No choice of a progress-making joint update or geometric supply is asserted.
-/

namespace FourColor.StripJointPrefixTransport

open SimpleGraph Color TriangleStripAnchors StripResponseSummary
open StripPartialColouring
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W]

/-- Restriction retains actual component histories. A full component can
meet several exterior components, whose choices must be coordinated. -/
theorem project_history (e : H →g G) {C D : G.Coloring Color}
    (history : History C D) : Nonempty (History (C.comp e) (D.comp e)) := by
  induction history with
  | refl => exact ⟨.refl _⟩
  | @cons C M D step rest ih =>
    cases step with
    | switch a b K =>
      have pair (v : W) :
          (C.swapOnKempeComponent a b K).comp e v =
            C.comp e v ∨ Equiv.swap a b (C.comp e v) =
              (C.swapOnKempeComponent a b K).comp e v := by
        by_cases hv : e v ∈ C.kempeComponentSet a b K
        · exact Or.inr (C.swapOnKempeComponent_apply_of_mem hv).symm
        · exact Or.inl (C.swapOnKempeComponent_apply_of_not_mem hv)
      have closure := Coloring.mem_kempeClosure_of_pointwise_swap
        (C.comp e) ((C.swapOnKempeComponent a b K).comp e) a b
        (fun v => (pair v).imp id Eq.symm)
      obtain ⟨first⟩ := nonempty_history_iff.mpr closure
      obtain ⟨last⟩ := ih
      exact ⟨first.append last⟩

omit [Fintype W] in
/-- The joint colouring supplies the exact retained source relation,
including its common interior witnesses. -/
theorem source_witness (holes : Finset (Fin 8))
    (read : (input0099.graph.induce {v | Live holes v}) →g G)
    (e : H →g G) (ports : Fin 11 → W)
    (aligned : ∀ i, read ⟨port i,live_port holes i⟩ = e (ports i))
    (C : G.Coloring Color) :
    StripSourceExtension.ProperBoundary (fun i => C (e (ports i))) ∧
      ∃ a c, StripPuncturedExtension.r5 holes (fun i => C (e (ports i))) a c := by
  let k : (input0099.graph.induce {v | Live holes v}).Coloring Color := C.comp read
  have agreement (i : Fin 11) :
      k ⟨port i,live_port holes i⟩ = C (e (ports i)) :=
    congrArg C (aligned i)
  constructor
  · intro i j edge
    have valid := k.valid (show
      (input0099.graph.induce {v | Live holes v}).Adj
        ⟨port i,live_port holes i⟩ ⟨port j,live_port holes j⟩ from edge)
    simpa only [agreement] using valid
  · exact (StripPuncturedExtension.terminal_iff holes _).mpr
      (validExcept_of_source _ holes k agreement)

/-- Whole joint histories preserve the retained source witness and
restrict to physical exterior histories. The endpoint colours are shared. -/
theorem joint_history (holes : Finset (Fin 8))
    (read : (input0099.graph.induce {v | Live holes v}) →g G)
    (e : H →g G) (ports : Fin 11 → W)
    (aligned : ∀ i, read ⟨port i,live_port holes i⟩ = e (ports i))
    {C D : G.Coloring Color} (history : History C D) :
    Nonempty (History (C.comp e) (D.comp e)) ∧
      StripSourceExtension.ProperBoundary (fun i => D (e (ports i))) ∧
      ∃ a c, StripPuncturedExtension.r5 holes (fun i => D (e (ports i))) a c := by
  exact ⟨project_history e history,source_witness holes read e ports aligned D⟩

/-- One joint component is a coherent exterior batch with a transported
source witness. No converse lifting of an arbitrary exterior move is used. -/
theorem joint_switch (holes : Finset (Fin 8))
    (read : (input0099.graph.induce {v | Live holes v}) →g G)
    (e : H →g G) (ports : Fin 11 → W)
    (aligned : ∀ i, read ⟨port i,live_port holes i⟩ = e (ports i))
    (C : G.Coloring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) :
    Nonempty (History (C.comp e) ((C.swapOnKempeComponent a b K).comp e)) ∧
      StripSourceExtension.ProperBoundary
        (fun i => C.swapOnKempeComponent a b K (e (ports i))) ∧
      ∃ x y, StripPuncturedExtension.r5 holes
        (fun i => C.swapOnKempeComponent a b K (e (ports i))) x y :=
  joint_history holes read e ports aligned (.cons (.switch C a b K) (.refl _))

end FourColor.StripJointPrefixTransport
