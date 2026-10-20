import MettapediaFourColor.WheelNeighborhood
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Actual paths along an exposed vertex star

Triangular closure makes consecutive neighbours adjacent. Any interval of
the complete cyclic star whose vertices remain in a specified region is
therefore a path in that same induced graph. The star degree is unrestricted.
-/

namespace FourColor.RotationStarArc

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap
open ExceptionalCoreOrientation

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  (rotation : Data G) (tri : Triangular rotation) (base : G.Dart)

def point (p : ℕ) : V := (WheelNeighborhood.around rotation base p).snd

omit [G.LocallyFinite] in
theorem corner (p : ℕ) : Corner rotation base.fst
    (point rotation base p) (point rotation base (p + 1)) := by
  have adjacent (k : ℕ) : G.Adj base.fst (point rotation base k) := by
    have edge := (WheelNeighborhood.around rotation base k).adj
    rw [WheelNeighborhood.around_fst] at edge
    exact edge
  refine ⟨adjacent p, adjacent (p + 1), ?_⟩
  have actual (k : ℕ) : (⟨(base.fst, point rotation base k), adjacent k⟩ : G.Dart) =
      WheelNeighborhood.around rotation base k := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext (WheelNeighborhood.around_fst rotation base k).symm rfl
  rw [actual, actual]
  exact WheelNeighborhood.around_step rotation base p

theorem point_injective [Finite V] (cyclic : rotation.IsVertexwiseCyclic) {p q : ℕ}
    (hp : p < G.degree base.fst) (hq : q < G.degree base.fst)
    (eq : point rotation base p = point rotation base q) : p = q := by
  have same := WheelNeighborhood.neighbor_injective rotation base cyclic rfl
    (show 0 < G.degree base.fst by omega) (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) eq
  exact congrArg Fin.val same

include tri in
theorem consecutive (p : ℕ) : G.Adj (point rotation base p) (point rotation base (p + 1)) := by
  have edge := consecutive_adjacent rotation tri (WheelNeighborhood.around rotation base p)
  rw [WheelNeighborhood.around_step] at edge
  exact edge

include tri in
theorem reachable (region : Set V) (a b : ℕ) (order : a ≤ b)
    (inside : ∀ p, a ≤ p → p ≤ b → point rotation base p ∈ region) :
    (G.induce region).Reachable
      ⟨point rotation base a, inside a le_rfl order⟩
      ⟨point rotation base b, inside b order le_rfl⟩ := by
  have go : ∀ k (bound : a + k ≤ b), (G.induce region).Reachable
      ⟨point rotation base a, inside a le_rfl order⟩
      ⟨point rotation base (a + k), inside (a + k) (by omega) bound⟩ := by
    intro k
    induction k with
    | zero => intro bound; exact .refl _
    | succ k ih =>
      intro bound
      have prior := ih (show a + k ≤ b by omega)
      apply prior.trans
      exact (show (G.induce region).Adj
        ⟨point rotation base (a + k), inside (a + k) (by omega) (by omega)⟩
        ⟨point rotation base (a + (k + 1)), inside (a + (k + 1)) (by omega) bound⟩
          from consecutive rotation tri base (a + k)).reachable
  have exact_end : a + (b - a) = b := by omega
  simpa only [exact_end] using go (b - a) (by omega)

end FourColor.RotationStarArc
