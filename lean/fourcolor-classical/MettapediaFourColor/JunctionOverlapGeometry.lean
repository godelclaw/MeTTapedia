import MettapediaFourColor.JunctionOverlapExchange
import MettapediaFourColor.JunctionArmGeometry

/-!
# Shared fields on two overlapping literal junctions

The junctions share thirty-five actual grid vertices. Their old fields do
not agree there. The two interior component exchanges give one proper field
on the entire induced union, preserving both boundary contracts. The union
may be used in any exterior satisfying its actual edge and boundary interface.
No occurrence or compatible-exterior existence theorem is asserted here.
-/
namespace FourColor.JunctionOverlapRepair
open TriangularColourFlux JunctionOverlapExchange
open JunctionArmGraph (gridAdjacent gridAdjacent_symm)
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

local instance (a b : ℤ × ℤ) : Decidable (gridAdjacent a b) :=
  inferInstanceAs (Decidable (_ ∈ _))

def position (i : Side) (v : JunctionFive.Vertex) : ℤ × ℤ :=
  if i = 0 then (-3,0) + JunctionFive.point v else (3,0) - JunctionFive.point v

def vertices : Finset (ℤ × ℤ) :=
  Finset.univ.image (position 0) ∪ Finset.univ.image (position 1)
abbrev Vertex := ↥vertices

theorem member : ∀ i v, position i v ∈ vertices := by
  intro i v
  fin_cases i <;> simp [vertices]

def site (i : Side) (v : JunctionFive.Vertex) : Vertex := ⟨position i v,member i v⟩

theorem vertex_count : vertices.card = 159 := by decide +kernel
theorem shared_count :
    (Finset.univ.image (position 0) ∩ Finset.univ.image (position 1)).card = 35 := by
  decide +kernel

theorem cross_agrees : ∀ v w,
    position 0 v = position 1 w → value 0 v = value 1 w := by decide +kernel

theorem cross_proper : ∀ v w,
    gridAdjacent (position 0 v) (position 1 w) → value 0 v ≠ value 1 w := by
  decide +kernel

lemma position_injective (i : Side) : Function.Injective (position i) := by
  intro v w same
  apply JunctionFive.point_injective
  fin_cases i <;> simpa [position] using same

lemma position_edge (i : Side) (v w : JunctionFive.Vertex)
    (edge : gridAdjacent (position i v) (position i w)) : JunctionFive.graph.Adj v w := by
  have left : position 0 w - position 0 v = JunctionFive.point w - JunctionFive.point v := by
    simp only [position,ite_true]
    abel
  have right : position 1 w - position 1 v = JunctionFive.point v - JunctionFive.point w := by
    simp only [position,show (1 : Side) ≠ 0 by decide,ite_false]
    abel
  fin_cases i
  · change position (0 : Side) w - position (0 : Side) v ∈ _ at edge
    rw [left] at edge
    exact edge
  · change position (1 : Side) w - position (1 : Side) v ∈ _ at edge
    rw [right] at edge
    exact (show JunctionFive.graph.Adj w v from edge).symm

theorem value_agrees (i j : Side) (v w : JunctionFive.Vertex)
    (same : position i v = position j w) : value i v = value j w := by
  by_cases ij : i = j
  · subst j
    exact congrArg (value i) (position_injective i same)
  · fin_cases i <;> fin_cases j
    · exact (ij rfl).elim
    · exact cross_agrees v w same
    · exact (cross_agrees w v same.symm).symm
    · exact (ij rfl).elim

theorem value_proper (i j : Side) (v w : JunctionFive.Vertex)
    (edge : gridAdjacent (position i v) (position j w)) : value i v ≠ value j w := by
  by_cases ij : i = j
  · subst j
    rw [← after_value,← after_value]
    exact (after i).valid (position_edge i v w edge)
  · fin_cases i <;> fin_cases j
    · exact (ij rfl).elim
    · exact cross_proper v w edge
    · exact (cross_proper w v (gridAdjacent_symm edge)).symm
    · exact (ij rfl).elim

/-- The unmodified fields fail to glue at an actual shared vertex. -/
theorem before_mismatch : ∃ v w,
    position 0 v = position 1 w ∧ before 0 v ≠ before 1 w := by decide +kernel

def graph : SimpleGraph Vertex where
  Adj v w := gridAdjacent v.val w.val
  symm := ⟨fun _ _ edge => gridAdjacent_symm edge⟩
  loopless := ⟨by intro v; norm_num [gridAdjacent,Prod.ext_iff]⟩


end FourColor.JunctionOverlapRepair
