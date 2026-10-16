import Mettapedia.GraphTheory.FourColor.FacialMatchingPreparation
import Mettapedia.GraphTheory.FourColor.L0SourceParityReturnObstruction

/-! # A facial matching flip can destroy colourability of the complement

The preserved native source has a matching-alternating hexagon. Flipping
its passive matching keeps exactly one matching edge at every source vertex,
but the complementary two-factor acquires an odd cycle. No proper source
field can have this new matching, regardless of recolouring history.

Only six facial edge identifiers and nine cycle edge identifiers are added.
The incidence is the existing source, and a graph homomorphism carries the
odd cycle into its actual edge-adjacency graph. The native rotation and face
identification are independently replayed. This is not an obstruction to
unrestricted exterior L0 repair, which can change other matching edges.
-/

namespace Mettapedia.GraphTheory.FourColor.FacialMatchingOddCycleObstruction

open _root_.SimpleGraph L0SourceParityReturnObstruction

def faceEdges : Finset SourceEdge := {0,15,17,40,68,1}

def flippedPassive (e : SourceEdge) : Prop :=
  if e ∈ faceEdges then sourceField 0 e ≠ 1 else sourceField 0 e = 1

instance (e : SourceEdge) : Decidable (flippedPassive e) := by
  unfold flippedPassive
  infer_instance

/-- The proposed matching is genuine at every literal source vertex. -/
theorem flipped_matching_one_per_vertex : ∀ v : Vertex,
    (Finset.univ.filter fun e : SourceEdge => v ∈ sourceInc e ∧ flippedPassive e).card = 1 := by
  decide +kernel

def oddEdges : Fin 9 → SourceEdge := ![4,36,37,39,40,48,47,49,5]

private theorem adjacent : ∀ i j : Fin 9, (_root_.SimpleGraph.cycleGraph 9).Adj i j →
    sewn.Adj (oddEdges i) (oddEdges j) := by decide +kernel

def oddCycleHom : _root_.SimpleGraph.cycleGraph 9 →g sewn where
  toFun := oddEdges
  map_rel' := fun {i j} h => adjacent i j h

theorem cycle_avoids_matching : ∀ i, ¬ flippedPassive (oddEdges i) := by decide +kernel

/-- An odd-cycle obstruction to every proper source field with this
matching. The argument quantifies over colourings, not search depth. -/
theorem no_source_field (D : sewn.Coloring (Fin 3))
    (matching : ∀ e, D e = 1 ↔ flippedPassive e) : False := by
  have nonpassive (i : Fin 9) : D (oddEdges i) ≠ 1 :=
    fun h => cycle_avoids_matching i ((matching _).mp h)
  have active (i : Fin 9) : D (oddEdges i) = 0 ∨ D (oddEdges i) = 2 := by
    have three : ∀ x : Fin 3, x ≠ 1 → x = 0 ∨ x = 2 := by decide +kernel
    exact three _ (nonpassive i)
  let two : (_root_.SimpleGraph.cycleGraph 9).Coloring Bool := .mk
    (fun i => decide (D (oddEdges i) = 0)) (by
      intro i j h same
      have different : D (oddEdges i) ≠ D (oddEdges j) := D.valid (oddCycleHom.map_adj h)
      rcases active i with hi | hi <;> rcases active j with hj | hj <;> simp_all)
  have colourable : (_root_.SimpleGraph.cycleGraph 9).Colorable 2 := by
    simpa using two.colorable
  have bound := colourable.chromaticNumber_le
  rw [_root_.SimpleGraph.chromaticNumber_cycleGraph_of_odd 9 (by omega) (by decide)] at bound
  norm_num at bound

end Mettapedia.GraphTheory.FourColor.FacialMatchingOddCycleObstruction
