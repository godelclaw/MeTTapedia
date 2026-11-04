import MettapediaFourColor.RefinedIcosahedralLabels
import MettapediaFourColor.MatchedRefinementCorridors
import MettapediaFourColor.TriangularRefinementBoundarySites

/-!
# A matching supplies six simultaneous icosahedral corridors

The six original edges meet every coarse vertex exactly once. At every
frequency divisible by three and at least six, they supply twelve centres
per refinement factor, with no coincident or adjacent centres. The centres
are actual degree-six vertices, including those on coarse seams.
-/

namespace FourColor.RefinedIcosahedralCorridors

open Mettapedia.GraphTheory.FourColor RefinedIcosahedralBelt
open TriangularRefinementCoordinates GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
set_option backward.isDefEq.respectTransparency false

def cell (i : Fin 6) : CoarseVertex :=
  match i.val with
  | 0 => (0,0)
  | 1 => (3,3)
  | 2 => (0,2)
  | 3 => (1,2)
  | 4 => (2,2)
  | _ => (3,2)

theorem matching : Function.Injective (matchedEnds RefinedIcosahedralLabels.labels cell) := by
  decide +kernel

theorem endpoints_cover : Function.Surjective (matchedEnds RefinedIcosahedralLabels.labels cell) := by
  decide +kernel

theorem edge_corners_distinct : ∀ c : CoarseVertex, ∀ s : Fin 3,
    Function.Injective (edgeCorners RefinedIcosahedralLabels.labels c s) := by
  decide +kernel

variable (m : ℕ) [NeZero m]

abbrev centre (p : Fin 6 × (Fin m × Bool)) :=
  corridorCentre (A := coarse) m (cell p.1) p.2.1 p.2.2

theorem centres_injective (large : 2 ≤ m) : Function.Injective (centre m) :=
  matched_centres_injective RefinedIcosahedralLabels.labels cell m large
    (fun i => RefinedIcosahedralLabels.corners_distinct (cell i)) matching
      (RefinedIcosahedralLabels.two (3*m))

theorem centres_independent (large : 2 ≤ m) (p q : Fin 6 × (Fin m × Bool)) :
    ¬ (rotationPrimalGraph (RefinedIcosahedralLabels.rotation (3*m))).Adj (centre m p) (centre m q) :=
  matched_centres_independent RefinedIcosahedralLabels.labels cell m large
    (fun i => RefinedIcosahedralLabels.corners_distinct (cell i)) matching
      (RefinedIcosahedralLabels.two (3*m)) p q

theorem centres_degree_six (p : Fin 6 × (Fin m × Bool)) :
    degree (RefinedIcosahedralLabels.rotation (3*m)) (centre m p) = 6 := by
  rcases p with ⟨c,i,b⟩
  cases b <;> apply RefinedIcosahedralLabels.down_degree

theorem number_of_centres : Fintype.card (Fin 6 × (Fin m × Bool)) = 12*m := by
  simp [Fintype.card_prod,Fintype.card_bool,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

end
end FourColor.RefinedIcosahedralCorridors
