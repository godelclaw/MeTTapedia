import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.TwoTipFourRecognition

/-!
# Distinct two-tip extras do not supply independent hats or a hub four-cut

The literal sphere has a ten-valent hub, eight degree-five rim vertices,
two separated degree-six tips and only degrees five or six elsewhere.
The tips have different extra neighbours. Two canonical attachment hats
are adjacent, but no induced quadrilateral passes through the hub.
An induced pentagon records the actual closing edge. This obstructs the
stated geometric dichotomy, not colouring or original-source reachability.
The finite checks concern only this small rotation, not colouring tables.
-/
namespace FourColor.TwoTipDistinctControl

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 25

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
  | 1 => ByteArray.mk #[2, 15, 24, 12, 8, 7]
  | 2 => ByteArray.mk #[1, 7, 6, 13, 3, 15]
  | 3 => ByteArray.mk #[2, 13, 4, 16, 15]
  | 4 => ByteArray.mk #[3, 13, 5, 17, 16]
  | 5 => ByteArray.mk #[4, 13, 6, 18, 17]
  | 6 => ByteArray.mk #[2, 7, 19, 18, 5, 13]
  | 7 => ByteArray.mk #[1, 8, 20, 19, 6, 2]
  | 8 => ByteArray.mk #[1, 12, 14, 9, 20, 7]
  | 9 => ByteArray.mk #[8, 14, 10, 21, 20]
  | 10 => ByteArray.mk #[9, 14, 11, 22, 21]
  | 11 => ByteArray.mk #[10, 14, 12, 23, 22]
  | 12 => ByteArray.mk #[1, 24, 23, 11, 14, 8]
  | 13 => ByteArray.mk #[2, 6, 5, 4, 3]
  | 14 => ByteArray.mk #[8, 12, 11, 10, 9]
  | 15 => ByteArray.mk #[0, 24, 1, 2, 3, 16]
  | 16 => ByteArray.mk #[0, 15, 3, 4, 17]
  | 17 => ByteArray.mk #[0, 16, 4, 5, 18]
  | 18 => ByteArray.mk #[0, 17, 5, 6, 19]
  | 19 => ByteArray.mk #[0, 18, 6, 7, 20]
  | 20 => ByteArray.mk #[0, 19, 7, 8, 9, 21]
  | 21 => ByteArray.mk #[0, 20, 9, 10, 22]
  | 22 => ByteArray.mk #[0, 21, 10, 11, 23]
  | 23 => ByteArray.mk #[0, 22, 11, 12, 24]
  | 24 => ByteArray.mk #[0, 23, 12, 1, 15]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 25,by omega⟩

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0,15),by decide +kernel⟩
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

def parent : V → V := ![0,15,15,16,17,18,19,20,20,21,22,23,24,3,9,
  0,0,0,0,0,0,0,0,0,0]
def rank : V → ℕ := ![0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

theorem descending : ∀ v : V, v ≠ 0 →
    parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 138 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

def rim (i : Fin 10) : V := ⟨15 + i.val,by omega⟩
def hat : Fin 6 → V := ![3,5,7,9,11,1]
def slot : Fin 6 → Fin 10 := ![0,2,4,5,7,9]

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

theorem attachment_edge : graph.Adj (hat 2) (hat 5) := by decide +kernel

theorem not_independent : ¬ ∀ i j : Fin 6, ¬ graph.Adj (hat i) (hat j) :=
  fun independent => independent 2 5 attachment_edge

theorem distinct_extras :
    (FiveRimAnnulus.turn (G := graph) (n := 5) rotation outer cyclic
      ((graph.degree_instance_independent outer.fst _ _).trans hub_degree)
      triangular 0 4).snd = 2 ∧
    (FiveRimAnnulus.turn (G := graph) (n := 5) rotation outer cyclic
      ((graph.degree_instance_independent outer.fst _ _).trans hub_degree)
      triangular 5 4).snd = 8 := by
  decide +kernel

theorem hub_neighbors : ∀ v : V, graph.Adj 0 v → ∃ i : Fin 10, v = rim i := by
  decide +kernel

theorem common_contact : ∀ v : V, v ≠ 0 → ¬ graph.Adj 0 v → ∀ i j : Fin 10,
    graph.Adj (rim i) v → graph.Adj (rim j) v →
      rim i = rim j ∨ graph.Adj (rim i) (rim j) := by
  decide +kernel

theorem no_induced_four_cycle : ¬ ∃ C : cycleGraph 4 ↪g graph, C 0 = 0 := by
  rintro ⟨C,atHub⟩
  have ab : graph.Adj 0 (C 1) := atHub ▸ C.map_adj_iff.mpr (by decide)
  have ad : graph.Adj 0 (C 3) := atHub ▸ C.map_adj_iff.mpr (by decide)
  obtain ⟨i,hi⟩ := hub_neighbors (C 1) ab
  obtain ⟨j,hj⟩ := hub_neighbors (C 3) ad
  have away : C 2 ≠ 0 := by
    rw [← atHub]
    exact fun same => (by decide : (2 : Fin 4) ≠ 0) (C.injective same)
  have ib : graph.Adj (rim i) (C 2) := hi ▸ C.map_adj_iff.mpr (by decide)
  have jb : graph.Adj (rim j) (C 2) := hj ▸ C.map_adj_iff.mpr (by decide)
  have outside : ¬ graph.Adj 0 (C 2) := by
    rw [← atHub]
    exact fun edge => (by decide : ¬ (cycleGraph 4).Adj 0 2) (C.map_adj_iff.mp edge)
  rcases common_contact (C 2) away outside i j ib jb with equal | adjacent
  · have same : C 1 = C 3 := hi.trans (equal.trans hj.symm)
    exact (by decide : (1 : Fin 4) ≠ 3) (C.injective same)
  · have edge : graph.Adj (C 1) (C 3) := by rwa [hi,hj]
    exact (by decide : ¬ (cycleGraph 4).Adj 1 3) (C.map_adj_iff.mp edge)

def five_point : Fin 5 → V := ![0,20,7,1,15]

def five_cycle : cycleGraph 5 ↪g graph where
  toFun := five_point
  inj' := by decide +kernel
  map_rel_iff' := by decide +kernel

end
end FourColor.TwoTipDistinctControl
