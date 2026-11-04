import Mettapedia.GraphTheory.FourColor.TriangularRefinementFaces

/-!
# Exact barycentric readings of refined triangular darts

The readings are constant around each fine primal vertex. At a coarse
seam the two edge weights reverse together with the two endpoint labels.
Thus a reading descends to an actual facial orbit of the cubic refinement.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor
open TriangularCellSubdivision TriangularRefinementFaces

/-- The source corner of an oriented elementary triangle side. -/
def point {k : ℕ} (d : Dart k) : ℕ × ℕ :=
  let i := d.1.1.2.1.val
  let j := d.1.1.2.2.val
  match d.1.1.1,d.2.val with
  | false,0 => (i,j)
  | false,1 => (i+1,j)
  | false,_ => (i,j+1)
  | true,0 => (i+1,j)
  | true,1 => (i+1,j+1)
  | true,_ => (i,j+1)

theorem point_bound {k : ℕ} (d : Dart k) : (point d).1 + (point d).2 ≤ k := by
  rcases d with ⟨⟨⟨b,i,j⟩,bound⟩,s⟩
  cases b <;> fin_cases s <;> simp [point] <;> simp_all <;> omega

/-- Crossing an interior edge and turning preserves the same actual corner. -/
theorem point_turn_flip {k : ℕ} (d : Dart k) (interior : ¬ Boundary d) :
    point (turn (flip d)) = point d := by
  rcases d with ⟨⟨⟨b,i,j⟩,bound⟩,s⟩
  cases b <;> fin_cases s
  all_goals have small := bound
  all_goals dsimp only at small
  all_goals norm_num at small
  all_goals simp [Boundary] at interior
  all_goals simp [point,turn,TriangularCellSubdivision.flip,up,down]
  all_goals try split_ifs
  all_goals simp_all [point,turn,up,down,Prod.mk.injEq] <;> omega

variable {V : Type*} [DecidableEq V]

def weight (v u : V) : ℕ := if v = u then 1 else 0

def localReading {k : ℕ} (vertices : Fin 3 → V) (d : Dart k) (v : V) : ℕ :=
  (k-(point d).1-(point d).2) * weight (vertices 0) v +
    (point d).1 * weight (vertices 1) v + (point d).2 * weight (vertices 2) v

theorem local_boundary {k : ℕ} (vertices : Fin 3 → V) (s : Fin 3) (t : Fin k) (v : V) :
    localReading vertices (boundaryDart s t) v =
      (k-t.val) * weight (vertices s) v + t.val * weight (vertices (s+1)) v := by
  have bound := t.isLt
  fin_cases s <;> simp [localReading,point,boundaryDart,up,reverse]
  all_goals have arithmetic : k - 1 - t.val + 1 = k - t.val := by omega
  all_goals have arithmetic' : k - (k - 1 - t.val + 1) = t.val := by omega
  all_goals simp [arithmetic,arithmetic',Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] <;> omega

theorem local_boundary_turn {k : ℕ} (vertices : Fin 3 → V) (s : Fin 3) (t : Fin k) (v : V) :
    localReading vertices (turn (boundaryDart s t)) v =
      (k-(t.val+1)) * weight (vertices s) v +
        (t.val+1) * weight (vertices (s+1)) v := by
  have bound := t.isLt
  fin_cases s <;> simp [localReading,point,turn,boundaryDart,up,reverse]
  all_goals have arithmetic : k - (k - 1 - t.val) - 1 = t.val := by omega
  all_goals have arithmetic' : k - (k - 1 - t.val) = t.val + 1 := by omega
  all_goals simp [arithmetic,arithmetic',Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
    Nat.sub_sub] <;> omega

end FourColor.TriangularRefinementCoordinates
