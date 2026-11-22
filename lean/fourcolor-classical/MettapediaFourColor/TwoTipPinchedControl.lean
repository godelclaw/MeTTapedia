import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.TwoTipFourRecognition

/-!
# A pinched two-tip sphere defeats the full-degree attachment supplier

Two pentagonal caps share one extra neighbour of the six-valent tips.
Every noncore degree is five or six, and the ten-valent hub has a
chordless rim with two even paths. The actual selected hats nevertheless
have edges between them. The same physical sphere supplies a separating
four-cycle through the hub, the two tips and the repeated extra vertex.
This refutes the unrestricted geometric supplier, not colourability or
reachability from an original five/six source.
-/
namespace FourColor.TwoTipPinchedControl

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 24

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
  | 1 => ByteArray.mk #[2, 15, 14, 11, 5, 12]
  | 2 => ByteArray.mk #[1, 12, 3, 16, 15]
  | 3 => ByteArray.mk #[2, 12, 4, 17, 16]
  | 4 => ByteArray.mk #[3, 12, 5, 18, 17]
  | 5 => ByteArray.mk #[1, 11, 19, 18, 4, 12]
  | 6 => ByteArray.mk #[7, 20, 19, 11, 10, 13]
  | 7 => ByteArray.mk #[6, 13, 8, 21, 20]
  | 8 => ByteArray.mk #[7, 13, 9, 22, 21]
  | 9 => ByteArray.mk #[8, 13, 10, 23, 22]
  | 10 => ByteArray.mk #[6, 11, 14, 23, 9, 13]
  | 11 => ByteArray.mk #[1, 14, 10, 6, 19, 5]
  | 12 => ByteArray.mk #[1, 5, 4, 3, 2]
  | 13 => ByteArray.mk #[6, 10, 9, 8, 7]
  | 14 => ByteArray.mk #[0, 23, 10, 11, 1, 15]
  | 15 => ByteArray.mk #[0, 14, 1, 2, 16]
  | 16 => ByteArray.mk #[0, 15, 2, 3, 17]
  | 17 => ByteArray.mk #[0, 16, 3, 4, 18]
  | 18 => ByteArray.mk #[0, 17, 4, 5, 19]
  | 19 => ByteArray.mk #[0, 18, 5, 11, 6, 20]
  | 20 => ByteArray.mk #[0, 19, 6, 7, 21]
  | 21 => ByteArray.mk #[0, 20, 7, 8, 22]
  | 22 => ByteArray.mk #[0, 21, 8, 9, 23]
  | 23 => ByteArray.mk #[0, 22, 9, 10, 14]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 24,by omega⟩

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0,14),by decide +kernel⟩
def rotation := FiniteStarRotation.rotation star symmetric loopless steps outer

theorem reaches : ∀ u : V, (star u).all (fun v => (star u).all (fun w =>
    decide (FiniteStarRotation.walk star u
      (((star u).idxOf w + (star u).length - (star u).idxOf v) %
        (star u).length) v = w))) = true := by
  intro u
  fin_cases u <;> decide +kernel

theorem cyclic : rotation.IsVertexwiseCyclic :=
  FiniteStarRotation.cyclic star symmetric loopless steps outer reaches

theorem triangular : Triangular rotation := by unfold Triangular; decide +kernel

def parent : V → V := ![0, 14, 15, 16, 17, 18, 19, 20, 21, 22, 14, 14,
  1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rank : V → ℕ := ![0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 132 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

def rim (i : Fin 10) : V := ⟨14 + i.val,by omega⟩
def hat (i : Fin 6) : V := ⟨if i.val < 3 then 2 * i.val + 1 else 2 * i.val,by
  have := i.isLt
  split_ifs <;> omega⟩
def slot (i : Fin 6) : Fin 10 := ⟨if i.val < 3 then 2 * i.val else 2 * i.val - 1,by
  have := i.isLt
  split_ifs <;> omega⟩

theorem hub_degree : graph.degree outer.fst = 10 := by rw [degree_length]; decide +kernel

theorem rim_reading : ∀ i : Fin 10, WheelNeighborhood.neighbor rotation outer i = rim i := by
  intro i
  fin_cases i <;> decide +kernel

theorem rim_degrees : ∀ i : Fin 10,
    graph.degree (rim i) = if i = 0 ∨ i = 5 then 6 else 5 := by
  intro i
  rw [degree_length]
  fin_cases i <;> decide +kernel

theorem rim_chordless : ∀ i j : Fin 10, graph.Adj (rim i) (rim j) →
    j = i - 1 ∨ j = i + 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem outside_profile : ∀ v : V, v ≠ 0 → graph.degree v = 5 ∨ graph.degree v = 6 := by
  intro v
  rw [degree_length]
  fin_cases v <;> decide +kernel

theorem hat_reading : ∀ i : Fin 6, hat i =
    (FiveRimAnnulus.turn (G := graph) (n := 5) rotation outer cyclic
      ((graph.degree_instance_independent outer.fst _ _).trans hub_degree) triangular (slot i)
      (graph.degree (rim (slot i)) - 1)).snd := by
  intro i
  fin_cases i <;> decide +kernel

theorem attachment_edge : graph.Adj (hat 0) (hat 2) := by decide +kernel

theorem not_independent : ¬ ∀ i j : Fin 6, ¬ graph.Adj (hat i) (hat j) :=
  fun independent => independent 0 2 attachment_edge

theorem repeated_extra :
    (FiveRimAnnulus.turn (G := graph) (n := 5) rotation outer cyclic
      ((graph.degree_instance_independent outer.fst _ _).trans hub_degree)
      triangular 0 4).snd = 11 ∧
    (FiveRimAnnulus.turn (G := graph) (n := 5) rotation outer cyclic
      ((graph.degree_instance_independent outer.fst _ _).trans hub_degree)
      triangular 5 4).snd = 11 := by
  decide +kernel

theorem four_cycle : graph.Adj 0 14 ∧ graph.Adj 14 11 ∧ graph.Adj 11 19 ∧
    graph.Adj 19 0 ∧ ¬ graph.Adj 0 11 ∧ ¬ graph.Adj 14 19 := by decide +kernel

theorem shared_extra_star : graph.degree 11 = 6 ∧
    ∀ v : V, graph.Adj 11 v → graph.degree v = 6 := by
  simp only [degree_length]
  decide +kernel

def cluster : Set V := {v | v = 0 ∨
  (∃ i : Fin 10, i ≠ 0 ∧ i ≠ 5 ∧ v = rim i) ∨ ∃ i : Fin 6, v = hat i}

instance : DecidablePred (· ∈ cluster) := fun v => inferInstanceAs
  (Decidable (v = 0 ∨ (∃ i : Fin 10, i ≠ 0 ∧ i ≠ 5 ∧ v = rim i) ∨
    ∃ i : Fin 6, v = hat i))

def componentLabel (v : V) : Fin 3 :=
  if v = 2 ∨ v = 4 ∨ v = 12 then 0 else if v = 7 ∨ v = 9 ∨ v = 13 then 1 else 2

theorem label_edge : ∀ u v : ↥clusterᶜ,
    (graph.induce clusterᶜ).Adj u v → componentLabel u.val = componentLabel v.val :=
  by decide +kernel

private theorem label_walk {u v : ↥clusterᶜ} (p : (graph.induce clusterᶜ).Walk u v) :
    componentLabel u.val = componentLabel v.val := by
  induction p with
  | nil => rfl
  | cons edge _ ih => exact (label_edge _ _ edge).trans ih

theorem complement_disconnected : ¬ (graph.induce clusterᶜ).Connected := by
  intro joined
  let a : ↥clusterᶜ := ⟨2,by decide +kernel⟩
  let b : ↥clusterᶜ := ⟨11,by decide +kernel⟩
  obtain ⟨p⟩ := joined.preconnected a b
  exact (by decide : componentLabel a.val ≠ componentLabel b.val) (label_walk p)

def boundary : Finset V := {0,14,11,19}
def left : Finset V := Finset.univ.filter fun v =>
  v ∈ boundary ∨ (1 ≤ v.val ∧ v.val ≤ 5) ∨ v = 12 ∨ (15 ≤ v.val ∧ v.val ≤ 18)
def right : Finset V := boundary ∪ (Finset.univ \ left)

theorem shore_partition : left ∪ right = Finset.univ ∧ left ∩ right = boundary ∧
    left.card = 14 ∧ right.card = 14 ∧
    ∀ u v : V, u ∈ left → u ∉ right → v ∈ right → v ∉ left → ¬ graph.Adj u v := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro u v
    decide +kernel +revert

theorem shore_boundary_degrees :
    (graph.induce (left : Set V)).degree ⟨0,by decide⟩ = 6 ∧
    (graph.induce (left : Set V)).degree ⟨14,by decide⟩ = 4 ∧
    (graph.induce (left : Set V)).degree ⟨11,by decide⟩ = 4 ∧
    (graph.induce (left : Set V)).degree ⟨19,by decide⟩ = 4 := by
  decide +kernel

end
end FourColor.TwoTipPinchedControl
