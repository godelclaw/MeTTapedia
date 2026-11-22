import MettapediaFourColor.TwoTipDistinctControl
import MettapediaFourColor.NativeCoreParity

/-!
# A literal pentagonal cap fails automatic native admission

The preserved sixteen-vertex rotation is spherical and has minimum four,
off-core upper bound six, nine odd noncore vertices, a low core neighbour,
and fewer darts than the distinct-extra source control. A remote vertex
has degree four. Thus all these checked conditions together do not supply
the remote-degree premise. This does not establish the identification of
this rotation with a generic source-derived cone or refute colourability.
-/
namespace FourColor.PentagonalAdmissionControl

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EulerianSphere ExceptionalOverlap GoertzelV24FaceDualConnectedness

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 16

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[9, 10, 11, 12, 13, 14, 15]
  | 1 => ByteArray.mk #[2, 9, 15, 7]
  | 2 => ByteArray.mk #[1, 7, 6, 8, 3, 9]
  | 3 => ByteArray.mk #[2, 8, 4, 10, 9]
  | 4 => ByteArray.mk #[3, 8, 5, 11, 10]
  | 5 => ByteArray.mk #[4, 8, 6, 12, 11]
  | 6 => ByteArray.mk #[2, 7, 13, 12, 5, 8]
  | 7 => ByteArray.mk #[1, 15, 14, 13, 6, 2]
  | 8 => ByteArray.mk #[2, 6, 5, 4, 3]
  | 9 => ByteArray.mk #[0, 15, 1, 2, 3, 10]
  | 10 => ByteArray.mk #[0, 9, 3, 4, 11]
  | 11 => ByteArray.mk #[0, 10, 4, 5, 12]
  | 12 => ByteArray.mk #[0, 11, 5, 6, 13]
  | 13 => ByteArray.mk #[0, 12, 6, 7, 14]
  | 14 => ByteArray.mk #[0, 13, 7, 15]
  | 15 => ByteArray.mk #[0, 14, 7, 1, 9]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 16,by omega⟩

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0,9),by decide +kernel⟩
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

def parent : V → V := ![0, 9, 9, 9, 10, 11, 12, 13, 2, 0, 0, 0, 0, 0, 0, 0]
def rank : V → ℕ := ![0, 2, 2, 2, 2, 2, 2, 2, 3, 1, 1, 1, 1, 1, 1, 1]

theorem descending : ∀ v : V, v ≠ 0 →
    parent v ∈ star v ∧ rank (parent v) < rank v := by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 84 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

def pentagon : cycleGraph 5 ↪g graph where
  toFun := ![0,14,7,1,9]
  inj' := by decide +kernel
  map_rel_iff' := by decide +kernel

theorem apex_ports : ∀ v : V, graph.Adj 15 v ↔ ∃ i : Fin 5, pentagon i = v := by
  decide +kernel

theorem apex_degree : graph.degree 15 = 5 := by rw [degree_length]; decide +kernel

theorem native_degree (v : V) : degree rotation.toRotationSystem v = (star v).length :=
  (EulerianSimpleColouring.degree graph rotation v).trans (degree_length v)

theorem geometry : Geometry rotation.toRotationSystem := EulerianSphere.ofSimple rotation sphere

theorem minimum : ∀ v : V, 4 ≤ degree rotation.toRotationSystem v := by
  intro v
  rw [native_degree]
  fin_cases v <;> decide +kernel

theorem upper : ∀ v : V, v ≠ 0 → degree rotation.toRotationSystem v ≤ 6 := by
  intro v away
  rw [native_degree]
  fin_cases v <;> first | exact (away rfl).elim | decide +kernel

theorem odd : (NativeCoreParity.oddOutside rotation.toRotationSystem 0).card = 9 := by
  simp only [NativeCoreParity.oddOutside,native_degree]
  decide +kernel

theorem low : ∃ v : V, (rotationPrimalGraph rotation.toRotationSystem).Adj 0 v ∧
    degree rotation.toRotationSystem v ≤ 4 := by
  refine ⟨14,?_,?_⟩
  · rw [EulerianSimpleColouring.primal]
    decide +kernel
  · rw [native_degree]
    decide +kernel

theorem smaller : Nat.card rotation.toRotationSystem.D <
    Nat.card TwoTipDistinctControl.rotation.toRotationSystem.D := by
  change Nat.card graph.Dart < Nat.card TwoTipDistinctControl.graph.Dart
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,darts,TwoTipDistinctControl.darts]
  decide

theorem remote_failure : ¬ ∀ v : V, v ≠ 0 →
    ¬ (rotationPrimalGraph rotation.toRotationSystem).Adj 0 v →
      5 ≤ degree rotation.toRotationSystem v := by
  intro remote
  have bound := remote 1 (by decide) (by
    rw [EulerianSimpleColouring.primal]
    decide +kernel)
  rw [native_degree] at bound
  change 5 ≤ 4 at bound
  omega

/-- All displayed induction inputs except the remote-degree bound hold simultaneously. -/
theorem obstruction : Geometry rotation.toRotationSystem ∧
    (∀ v : V, 4 ≤ degree rotation.toRotationSystem v) ∧
    (∀ v : V, v ≠ 0 → degree rotation.toRotationSystem v ≤ 6) ∧
    (NativeCoreParity.oddOutside rotation.toRotationSystem 0).card ≤ 12 ∧
    (∃ v : V, (rotationPrimalGraph rotation.toRotationSystem).Adj 0 v ∧
      degree rotation.toRotationSystem v ≤ 4) ∧
    Nat.card rotation.toRotationSystem.D <
      Nat.card TwoTipDistinctControl.rotation.toRotationSystem.D ∧
    ¬ (∀ v : V, v ≠ 0 → ¬ (rotationPrimalGraph rotation.toRotationSystem).Adj 0 v →
      5 ≤ degree rotation.toRotationSystem v) :=
  ⟨geometry,minimum,upper,by rw [odd]; decide,low,smaller,remote_failure⟩

end
end FourColor.PentagonalAdmissionControl
