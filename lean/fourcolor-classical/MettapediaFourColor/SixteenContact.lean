import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.TriangularRotationSphere

/-!
# Sharpness of the all-five rim threshold

Rotation from the dual output of Gunnar Brinkmann's fullgen (plantri 5.8,
order 28, code 7). The checks use just these cyclic lists. No completeness
or correctness property of the generator is assumed.
-/
namespace FourColor.SixteenContact
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap
abbrev V := Fin 16
def star : V → List V :=
  ![[1,2,3,4,5],
    [0,5,6,7,8,2],
    [0,1,8,9,3],
    [0,2,9,10,4],
    [0,3,10,11,5],
    [0,4,11,12,6,1],
    [1,5,12,13,7],
    [1,6,13,14,8],
    [1,7,14,9,2],
    [2,8,14,10,3],
    [3,9,14,15,11,4],
    [4,10,15,12,5],
    [5,11,15,13,6],
    [6,12,15,14,7],
    [7,13,15,10,9,8],
    [10,14,13,12,11]]

private theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
private theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
private theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))

private theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

private def outer : graph.Dart := ⟨(0,1),by decide +kernel⟩
def rotation := FiniteStarRotation.rotation star symmetric loopless steps outer

private def parent : V → V :=
  ![1,0,0,0,0,0,1,1,1,2,3,4,5,6,7,10]

private theorem descending : ∀ v : V, v ≠ 0 →
    parent v ∈ star v ∧ (parent v).val < v.val := by decide +kernel

private theorem reaches : ∀ u : V, (star u).all (fun v => (star u).all (fun w =>
    decide (FiniteStarRotation.walk star u
      (((star u).idxOf w + (star u).length - (star u).idxOf v) % (star u).length) v = w))) =
    true := by decide +kernel

private theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

private theorem dart_count : Fintype.card graph.Dart = 84 := by
  rw [graph.dart_card_eq_sum_degrees]
  simp only [degree_length]
  decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation
    (by unfold Triangular; decide +kernel)
    (FiniteStarRotation.connected star symmetric loopless 0 parent Fin.val descending)
    (FiniteStarRotation.cyclic star symmetric loopless steps outer reaches)
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [dart_count]; decide)

theorem degrees (v : V) : graph.degree v = 5 ∨ graph.degree v = 6 := by
  rw [degree_length]
  exact (by decide +kernel : ∀ u : V, (star u).length = 5 ∨ (star u).length = 6) v

theorem contact : ∀ v, ∃ w, graph.Adj v w ∧ graph.degree w = 6 := by
  simp only [degree_length]
  decide +kernel

theorem no_all_five : ¬ ∃ v, ∀ w, graph.Adj v w → graph.degree w = 5 := by
  rintro ⟨v,h⟩
  obtain ⟨w,e,six⟩ := contact v
  exact absurd ((h w e).symm.trans six) (by decide)

theorem sixes (v : V) :
    graph.degree v = 6 ↔ v = 1 ∨ v = 5 ∨ v = 10 ∨ v = 14 := by
  rw [degree_length]
  fin_cases v <;> decide

end FourColor.SixteenContact
