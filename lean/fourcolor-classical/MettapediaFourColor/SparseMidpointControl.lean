import MettapediaFourColor.MidpointColouring
import MettapediaFourColor.MidpointRecognition
import MettapediaFourColor.SparseOddWheelControl

/-!
# Recovering the midpoint sphere behind the saved native child

Only four cyclic rows change when its `0--18` diagonal is replaced by
`12--13`. The resulting sphere has twelve marked corners. Its coarse
colouring handles the changed diagonal and the further corner-to-midpoint
contacts jointly, without a colouring assignment in the input.
-/
namespace FourColor.SparseMidpointControl

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
open MidpointSubdivision

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := SparseOddWheelControl.V

def star (v : V) : List V :=
  match v.val with
  | 0 => [12,13,16,14,15]
  | 12 => [0,15,20,1,18,13]
  | 13 => [0,12,18,5,34,16]
  | 18 => [1,19,33,5,13,12]
  | _ => SparseOddWheelControl.star v

private theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
private theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
private theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance adjacencyDecision : DecidableRel graph.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))

private theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0,12),by decide +kernel⟩
def rotation := FiniteStarRotation.rotation star symmetric loopless steps outer

private theorem reaches : ∀ u : V, (star u).all (fun v => (star u).all (fun w =>
    decide (FiniteStarRotation.walk star u
      (((star u).idxOf w + (star u).length - (star u).idxOf v) %
        (star u).length) v = w))) = true := by
  intro u
  fin_cases u <;> decide +kernel

private def parent (v : V) : V := if v = 18 then 12 else SparseOddWheelControl.parent v
private def rank (v : V) : ℕ := 2 * SparseOddWheelControl.rank v + if v = 18 then 1 else 0

private theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel

private theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

private theorem count : Fintype.card graph.Dart = 240 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation
    (by unfold Triangular; decide +kernel)
    (FiniteStarRotation.connected star symmetric loopless 0 parent rank descending)
    (FiniteStarRotation.cyclic star symmetric loopless steps outer reaches)
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [count]; decide)

def marks (v : V) : Prop := (star v).length = 5
instance marksDecision : DecidablePred marks := fun _ => inferInstanceAs (Decidable (_ = _))

private theorem degrees_list (v : V) : (star v).length = 5 ∨ (star v).length = 6 :=
  (by decide +kernel : ∀ v : V, (star v).length = 5 ∨ (star v).length = 6) v

private theorem opposite_list : ∀ a b : V, b ∈ star a → marks a → ∀ i : Fin 6,
    marks (FiniteStarRotation.walk star b i.val a) ↔ i = 0 ∨ i = 3 := by
  decide +kernel

private theorem separate_list : ∀ u v : V, v ∈ star u → marks u → ¬ marks v := by
  decide +kernel

private theorem touches_list : ∀ v : V, ¬ marks v → ∃ w, w ∈ star v ∧ marks w := by
  decide +kernel

private theorem compatible_list : ∀ u v : V, SparseOddWheelControl.graph.Adj u v →
    v ∈ star u ∨ (marks u ∧ ¬ marks v) ∨ (¬ marks u ∧ marks v) := by
  decide +kernel

attribute [-instance] marksDecision
attribute [local instance] Classical.propDecidable

theorem pattern : Pattern rotation marks where
  degrees v := by
    rcases degrees_list v with five | six
    · exact Or.inl ((graph.degree_instance_independent v _ _).trans
        ((degree_length v).trans five))
    · exact Or.inr ((graph.degree_instance_independent v _ _).trans
        ((degree_length v).trans six))
  midpoint_six v absent := (graph.degree_instance_independent v _ _).trans
    ((degree_length v).trans ((degrees_list v).resolve_left absent))
  separate := fun edge atCorner => separate_list _ _ edge atCorner
  touches := touches_list
  opposite d atD i := by
    have same : ((rotation.vertexRotation ^ i.val) d.symm).snd =
        FiniteStarRotation.walk star d.snd i.val d.fst :=
      (FiniteStarRotation.pow_reading star symmetric loopless steps outer i.val d.symm).2
    rw [same]
    exact opposite_list d.fst d.snd d.adj atD i

private theorem classicalSphere : @SphericalSixStarSupply.Sphere V _ _ graph
    (fun u v => Classical.propDecidable (graph.Adj u v)) rotation := by
  have decision : (fun u v => Classical.propDecidable (graph.Adj u v)) = adjacencyDecision := by
    funext u v
    apply Subsingleton.elim
  exact decision.symm ▸ sphere

private theorem smallCorners : Fintype.card (Vertex marks) ≤ 14 := by
  have count := vertex_count rotation pattern classicalSphere
  have total : Fintype.card V = 42 := Fintype.card_fin _
  omega

theorem compatible : CompatibleEdges marks graph SparseOddWheelControl.graph := by
  intro u v edge
  exact compatible_list u v edge

theorem saved_child_colourable : SparseOddWheelControl.graph.Colorable 4 := by
  exact colourable_of_small rotation pattern classicalSphere _ compatible smallCorners

end
end FourColor.SparseMidpointControl
