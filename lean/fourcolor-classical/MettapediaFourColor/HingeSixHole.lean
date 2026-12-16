import MettapediaFourColor.HexagonTriangleFilling
import MettapediaFourColor.HingeFanDisk

/-!
# The three edges of the central triangle, with the old vertices retained

The first flip replaces spoke zero by a chord between its neighbours.
Closing the pentagon from the opposite spoke adds the other two chords.
-/
namespace FourColor.HexagonTriangleFilling
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open EulerianSphere TriangularFlip PolygonHole FanHoleStar
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (arity : degree R (R.vertOf d) = 6) (simple : SimpleAt R (R.vertOf d))

local notation "P" => program R d geometry arity simple
local notation "Q" => peeled R d geometry arity simple
local notation "D" => root R d geometry arity simple

abbrev image (v : V) : (P).Vertex := vertexLabel (n := 5) (Q) (D) v

theorem retained {x y : V} (hx : x ≠ R.vertOf d) (hy : y ≠ R.vertOf d)
    (a : (rotationPrimalGraph (Q)).Adj x y) :
    (rotationPrimalGraph (P).fill).Adj (image R d geometry arity simple x)
      (image R d geometry arity simple y) :=
  edge_preserved_away (P).result (P).site.dart (P).sphere (P).site.arity
    (P).site.allowed (P).site.boundary
    (fun h => hx (h.trans (P).root_hub)) (fun h => hy (h.trans (P).root_hub)) a

theorem diagonal :
    (rotationPrimalGraph (Q)).Adj (oldNeighbour R d 5) (oldNeighbour R d 1) := by
  rw [← corner_previous R d geometry arity simple,← corner_next R d geometry arity simple]
  have sep := distinct R d geometry arity simple
  have ne := R.no_self_loops d
  have diff : R.alpha d ≠ d := fun h => ne (congrArg R.vertOf h.symm)
  refine ⟨d,?_,?_⟩
  · exact (flipLabel_eq R d geometry sep d).trans (ite_eq_left rfl)
  · change flipLabel R d (R.alpha d) = _
    rw [flipLabel_eq R d geometry sep,ite_eq_right diff,ite_eq_left rfl]

local notation "f" => (fun i => image R d geometry arity simple (oldNeighbour R d i))

theorem from_opposite (i : Fin 5) (hi : order i ≠ 3) :
    (rotationPrimalGraph (P).fill).Adj (f 3) (f (order i)) := by
  have step := dart_edge_or_equal (P).result (P).site.dart (P).sphere
    (P).site.arity (P).site.allowed (P).site.boundary (spoke (Q) (D) i)
  have left : image R d geometry arity simple ((Q).vertOf (spoke (Q) (D) i)) = f 3 := by
    rw [spoke_source]
    apply Subtype.ext
    have rootEq := pentagon_neighbour R d geometry arity simple 0
    exact (label_hub (n := 5) (Q) (D)).trans (rootEq.trans
      (label_retained (n := 5) (Q) (D) ⟨_,fun h => neighbour_away R d (3 : Fin 6)
        (h.trans (P).root_hub)⟩).symm)
  have right : image R d geometry arity simple (neighbour (Q) (D) i) = f (order i) :=
    congrArg _ (pentagon_neighbour R d geometry arity simple i)
  change image R d geometry arity simple ((Q).vertOf (spoke (Q) (D) i)) =
    image R d geometry arity simple (neighbour (Q) (D) i) ∨
    (rotationPrimalGraph (P).fill).Adj
      (image R d geometry arity simple ((Q).vertOf (spoke (Q) (D) i)))
      (image R d geometry arity simple (neighbour (Q) (D) i)) at step
  rw [left,right] at step
  refine step.resolve_left ?_
  intro same
  have proj (j : Fin 6) : (f j).val = oldNeighbour R d j :=
    label_retained (n := 5) (Q) (D)
      ⟨_,fun h => neighbour_away R d j (h.trans (P).root_hub)⟩
  exact hi ((fan_boundary R d geometry (Or.inr rfl) arity simple)
    ((proj _).symm.trans ((congrArg Subtype.val same.symm).trans (proj 3))))

theorem central {i j : Fin 6} (a : i.val % 2 = 1) (b : j.val % 2 = 1) (ne : i ≠ j) :
    (rotationPrimalGraph (P).fill).Adj (f i) (f j) := by
  have x : (rotationPrimalGraph (P).fill).Adj (f 3) (f 1) :=
    from_opposite R d geometry arity simple 3 (by decide)
  have y : (rotationPrimalGraph (P).fill).Adj (f 3) (f 5) :=
    from_opposite R d geometry arity simple 2 (by decide)
  have z : (rotationPrimalGraph (P).fill).Adj (f 5) (f 1) :=
    retained R d geometry arity simple (neighbour_away R d _) (neighbour_away R d _)
      (diagonal R d geometry arity simple)
  have cases' (k : Fin 6) (h : k.val % 2 = 1) : k = 1 ∨ k = 3 ∨ k = 5 := by omega
  rcases cases' i a with rfl|rfl|rfl <;> rcases cases' j b with rfl|rfl|rfl <;>
    first | contradiction | exact x | exact y | exact z | exact x.symm | exact y.symm | exact z.symm

end
end FourColor.HexagonTriangleFilling
