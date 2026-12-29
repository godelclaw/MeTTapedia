import MettapediaFourColor.LocalPortFreezeCounts

/-!
# Spherical geometry for every height and every choice of insertions
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

open SimpleGraphDartRotation ExceptionalOverlap

theorem balance (c : Circle I) (h : ℕ) :
    Fintype.card (c.mesh h).Dart + 12 = 6 * Fintype.card (Node c h) := by
  let f := fun u => (c.star h u).length
  have t : Nat.card (c.mesh h).Dart = ∑ u, f u := (c.atlas h).book.dart_count
  rw [Nat.card_eq_fintype_card] at t
  rw [t,← Equiv.sum_comp (parts c h).symm f, size]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
  have fill (s : Bool) (i : ↥c.marked) : f (centre s i.val i.property) = 5 := rfl
  change ((∑ j, ∑ i, ∑ b, f (ring true j (i,b))) +
      (∑ j, ∑ i, ∑ b, f (ring false j (i,b)))) +
      ((f (pole true) + f (pole false)) +
      ((∑ i : ↥c.marked, f (centre true i.val i.property)) +
       (∑ i : ↥c.marked, f (centre false i.val i.property)))) + 12 = _
  simp only [fill,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,smul_eq_mul]
  have one := sleeve_count c h true
  have two := sleeve_count c h false
  simp only [Fintype.sum_prod_type] at one two
  unfold f
  linear_combination one + two

def outside (c : Circle I) (h : ℕ) : (c.mesh h).Dart :=
  ⟨(pole false, ring false (Fin.last h) (c.root,false)),outer_edge false _⟩

def drawing (c : Circle I) (h : ℕ) : Data (c.mesh h) := (c.atlas h).book.rotation (c.outside h)

theorem triangles (c : Circle I) (h : ℕ) : Triangular (c.drawing h) :=
  (c.atlas h).triangular _

theorem sphere (c : Circle I) (h : ℕ) :
    SphericalSixStarSupply.Sphere (c.mesh h) (c.drawing h) :=
  TriangularRotationSphere.of_dart_count (c.drawing h) (triangles c h)
    (connected_graph c h) ((c.atlas h).book.cyclic _) (balance c h)

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
