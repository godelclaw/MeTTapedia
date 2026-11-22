import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.FiveRimAnnulus

/-!
# A physical obstruction to a boundary-only two-tip independence argument

This actual simple triangular sphere has a degree-ten hub, eight
five-valent rim vertices, two six-valent tips and ordinary outer vertices
of degree five or six. Two alternating attachments are adjacent. Its two
far interior vertices have degree three, so it is excluded from the
inherited five/six source domain. The obstruction requires that interior
hypothesis in any valid attachment-independence argument; it does not
refute the proposed operation on admitted sources.
-/
namespace FourColor.TwoTipBoundaryControl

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
  | 1 => ByteArray.mk #[2, 15, 12, 13, 11, 10]
  | 2 => ByteArray.mk #[1, 10, 9, 3, 16, 15]
  | 3 => ByteArray.mk #[2, 9, 8, 4, 17, 16]
  | 4 => ByteArray.mk #[3, 8, 7, 5, 18, 17]
  | 5 => ByteArray.mk #[4, 7, 14, 6, 19, 18]
  | 6 => ByteArray.mk #[5, 14, 7, 20, 19]
  | 7 => ByteArray.mk #[4, 8, 20, 6, 14, 5]
  | 8 => ByteArray.mk #[3, 9, 21, 20, 7, 4]
  | 9 => ByteArray.mk #[2, 10, 22, 21, 8, 3]
  | 10 => ByteArray.mk #[1, 11, 23, 22, 9, 2]
  | 11 => ByteArray.mk #[1, 13, 12, 24, 23, 10]
  | 12 => ByteArray.mk #[1, 15, 24, 11, 13]
  | 13 => ByteArray.mk #[1, 12, 11]
  | 14 => ByteArray.mk #[5, 7, 6]
  | 15 => ByteArray.mk #[0, 24, 12, 1, 2, 16]
  | 16 => ByteArray.mk #[0, 15, 2, 3, 17]
  | 17 => ByteArray.mk #[0, 16, 3, 4, 18]
  | 18 => ByteArray.mk #[0, 17, 4, 5, 19]
  | 19 => ByteArray.mk #[0, 18, 5, 6, 20]
  | 20 => ByteArray.mk #[0, 19, 6, 7, 8, 21]
  | 21 => ByteArray.mk #[0, 20, 8, 9, 22]
  | 22 => ByteArray.mk #[0, 21, 9, 10, 23]
  | 23 => ByteArray.mk #[0, 22, 10, 11, 24]
  | 24 => ByteArray.mk #[0, 23, 11, 12, 15]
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

def parent : V → V := ![
  0, 15, 15, 16, 17, 18, 19, 20, 20, 21, 22, 23, 15,
  12, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rank : V → ℕ := ![0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v :=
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
def hat (i : Fin 6) : V := ⟨2 * i.val + 2,by omega⟩
def slot (i : Fin 6) : Fin 10 := ⟨if i.val < 3 then 2 * i.val else 2 * i.val - 1,by
  split_ifs <;> have := i.isLt <;> omega⟩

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

theorem outer_degrees : ∀ v : V, 1 ≤ v.val → v.val ≤ 12 →
    graph.degree v = 5 ∨ graph.degree v = 6 := by
  intro v
  rw [degree_length]
  fin_cases v <;> decide +kernel

theorem hat_reading : ∀ i : Fin 6, hat i =
    (FiveRimAnnulus.turn (G := graph) (n := 5) rotation outer cyclic
      ((graph.degree_instance_independent outer.fst _ _).trans hub_degree) triangular (slot i)
      (graph.degree (rim (slot i)) - 1)).snd := by
  intro i
  fin_cases i <;> decide +kernel

theorem attachment_edge : graph.Adj (hat 0) (hat 4) := by decide +kernel

theorem not_independent : ¬ ∀ i j : Fin 6, ¬ graph.Adj (hat i) (hat j) :=
  fun independent => independent 0 4 attachment_edge

theorem far_three : ¬ graph.Adj 0 13 ∧ graph.degree 13 = 3 := by
  rw [degree_length]
  decide +kernel

theorem far_threes : (¬ graph.Adj 0 13 ∧ graph.degree 13 = 3) ∧
    (¬ graph.Adj 0 14 ∧ graph.degree 14 = 3) := by
  simp only [degree_length]
  decide +kernel

theorem outside_profile : ∀ v : V, v ≠ 0 → v ≠ 13 → v ≠ 14 →
    graph.degree v = 5 ∨ graph.degree v = 6 := by
  intro v
  rw [degree_length]
  fin_cases v <;> decide +kernel

theorem not_five_six : ¬ ∀ v : V, v ≠ 0 → graph.degree v = 5 ∨ graph.degree v = 6 := by
  intro profile
  have bad := profile 13 (by decide)
  rw [far_three.2] at bad
  omega

end
end FourColor.TwoTipBoundaryControl
