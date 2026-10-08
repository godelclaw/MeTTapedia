import MettapediaFourColor.StripTriangleBlocking
import MettapediaFourColor.StripSourceDecision
import MettapediaFourColor.StripNeighbourExample

/-!
# Two exact terminal obstructions and two actual reconstruction consumers

Both proper boundary words admit a seven-vertex joint witness. One permits
only one closing colour, while the other permits two; neither closes.
The computed relation has one ordered pair in each case.

The existing neighbour repair supplies an unblocked closing colour in each
of its two actual planar surroundings. The joint triangle law then colours
the whole source and glues it to the entire repaired exterior.
-/

namespace FourColor.StripTriangleBlockingExample

open SimpleGraph Color TriangleStripAnchors StripResponseSummary StripSourceExtension
open StripPartialColouring SimpleGraph.BinaryConstraints.JointTriangle

def blockedBoundary : Bool → Boundary
  | false => ![c0,c1,c0,c1,c0,c1,c0,c2,c0,c1,c3]
  | true => ![c0,c1,c0,c1,c2,c0,c1,c0,c3,c0,c1]

def rightColour (s : Bool) : Color := if s then c3 else c0

theorem table_checked : ∀ s a d,
    StripSourceDecision.read (StripSourceDecision.t4 (blockedBoundary s)) a d = true ↔
      a = c2 ∧ d = rightColour s := by decide +kernel

theorem retained_exact (s : Bool) (a d : Color) :
    r4 (blockedBoundary s) a d ↔ a = c2 ∧ d = rightColour s := by
  rw [← StripSourceDecision.t4_correct]
  exact table_checked s a d

theorem available_exact : ∀ s c,
    unary (blockedBoundary s) 7 c ↔ c = c2 ∨ (s = true ∧ c = c3) := by
  decide +kernel

theorem proper : ∀ s, ProperBoundary (blockedBoundary s) := by decide +kernel

/-- Each retained pair comes from a genuine colouring of the seven-vertex piece. -/
theorem seven_witness (s : Bool) : ∃ f, ValidExcept (blockedBoundary s) {7} f := by
  have pair := (retained_exact s c2 (rightColour s)).mpr ⟨rfl,rfl⟩
  obtain ⟨f,hf,_,_⟩ := (StripTriangleBlocking.prefix_iff _ _ _).mp pair
  exact ⟨f,hf⟩

theorem blocked (s : Bool) :
    ∀ c, unary (blockedBoundary s) 7 c → Blocks (r4 (blockedBoundary s)) c := by
  intro c hc a d pair
  obtain ⟨ha,hd⟩ := (retained_exact s a d).mp pair
  rcases (available_exact s c).mp hc with same | ⟨rfl,same⟩
  · exact Or.inl (same.trans ha.symm)
  · exact Or.inr (same.trans hd.symm)

theorem no_terminal (s : Bool) : ¬ ∃ a d, r5 (blockedBoundary s) a d := by
  intro terminal
  exact (no_close_iff _ _).mpr (blocked s)
    ((StripTriangleBlocking.terminal_iff_close _).mp terminal)

theorem no_source_trace (s : Bool) :
    ¬ KempeBoundarySplit.GraphTrace input0099.graph input0099.boundary
      (trace (List.ofFn (blockedBoundary s))) := no_trace _ (no_terminal s)

/-- The list law supplies a compatible shared pair, not separate marginals. -/
theorem neighbour_selected (b : Boundary) (fits : ∀ i, b i ∈ StripNeighbourRepair.after i) :
    unary b 7 c2 ∧ ¬ Blocks (r4 b) c2 := by
  have valid := StripNeighbourRepair.core_valid b fits
  have prior : ValidExcept b {7} StripNeighbourRepair.coreColour :=
    ⟨fun v _ => valid.1 v,fun e he _ _ => valid.2 e he⟩
  exact ⟨valid.1 7,StripTriangleBlocking.unblocked_of_prefix b _ prior
    (by decide +kernel) (by decide +kernel)⟩

noncomputable def repairedExterior (s : Bool) :
    (StripNeighbourExample.exterior s).Coloring Color :=
  StripNeighbourRepair.released (StripNeighbourExample.state s) (StripNeighbourExample.ports s)
    (StripNeighbourExample.initial s) (StripNeighbourExample.first s).component
    (StripNeighbourExample.release_guards s).1 (StripNeighbourExample.release_guards s).2

theorem repaired_lists (s : Bool) (i : Fin 11) :
    repairedExterior s (StripNeighbourExample.ports s i) ∈ StripNeighbourRepair.after i := by
  exact StripNeighbourRepair.after_lists (StripNeighbourExample.state s)
    (StripNeighbourExample.ports s) (StripNeighbourExample.initial s)
    (StripNeighbourExample.first s).component
    (StripNeighbourExample.first_guards s).1 (StripNeighbourExample.first_guards s).2.1
    (StripNeighbourExample.first_guards s).2.2.1 (StripNeighbourExample.first_guards s).2.2.2.1
    (fun i j edge => StripNeighbourReconstruction.port_edges
      (StripNeighbourExample.ambient s) (StripNeighbourExample.sourceHom s)
      StripNeighbourExample.source_injective i j edge)
    (StripNeighbourExample.release_guards s).1 (StripNeighbourExample.release_guards s).2
    (fun _ _ eq => Fin.ext (congrArg (fun t : Fin 19 => t.val)
      (StripNeighbourExample.source_injective eq))) i

/-- The new joint selection contract is consumed in both literal planar maps. -/
theorem reconstructed (s : Bool) :
    ∃ whole : (StripNeighbourExample.ambient s).Coloring Color,
      ∀ x ∈ StripNeighbourExample.exteriorSet s, whole x = repairedExterior s x := by
  have chosen := neighbour_selected
    (StripTriangleBlocking.boundary (StripNeighbourExample.ambient s)
      (StripNeighbourExample.sourceHom s) (repairedExterior s)) (repaired_lists s)
  exact StripTriangleBlocking.reconstruct (StripNeighbourExample.ambient s)
    (StripNeighbourExample.sourceHom s) StripNeighbourExample.source_injective
    (StripNeighbourExample.core_stars s) (repairedExterior s) chosen.1 chosen.2

end FourColor.StripTriangleBlockingExample
