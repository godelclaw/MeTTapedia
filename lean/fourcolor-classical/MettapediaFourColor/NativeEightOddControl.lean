import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.NativeEightOddColouring

/-!
# A complete eight-odd native consumer without a colouring table

The literal data specifies complete cyclic stars, not colourings. The
rotation, triangular faces and spherical Euler identity are checked
independently of the colouring reconstruction.
-/
namespace FourColor.NativeEightOddControl
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 11

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[6, 7, 8, 9, 10]
  | 1 => ByteArray.mk #[2, 6, 10, 5]
  | 2 => ByteArray.mk #[1, 5, 4, 3, 7, 6]
  | 3 => ByteArray.mk #[2, 4, 8, 7]
  | 4 => ByteArray.mk #[2, 5, 9, 8, 3]
  | 5 => ByteArray.mk #[1, 10, 9, 4, 2]
  | 6 => ByteArray.mk #[0, 10, 1, 2, 7]
  | 7 => ByteArray.mk #[0, 6, 2, 3, 8]
  | 8 => ByteArray.mk #[0, 7, 3, 4, 9]
  | 9 => ByteArray.mk #[0, 8, 4, 5, 10]
  | 10 => ByteArray.mk #[0, 9, 5, 1, 6]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 11, by omega⟩

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0,9), by decide +kernel⟩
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

def parent : V → V := ![0,10,6,7,9,9,0,0,0,0,0]
def rank : V → ℕ := ![0,2,2,2,2,2,1,1,1,1,1]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 54 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

def core : V := 2

theorem native_degree (v : V) : degree rotation.toRotationSystem v = graph.degree v :=
  EulerianSimpleColouring.degree graph rotation v

theorem native_primal : rotationPrimalGraph rotation.toRotationSystem = graph :=
  EulerianSimpleColouring.primal graph rotation

theorem upper : ∀ v, v ≠ core → graph.degree v ≤ 6 := by
  simp_rw [degree_length]
  decide +kernel

theorem remote : ∀ v, v ≠ core → ¬ graph.Adj core v → 5 ≤ graph.degree v := by
  simp_rw [degree_length]
  decide +kernel

theorem odd_exact : (NativeCoreParity.oddOutside rotation.toRotationSystem core).card = 8 := by
  simp only [NativeCoreParity.oddOutside,native_degree,degree_length]
  decide +kernel

theorem colourable : graph.Colorable 4 := by
  have colour := NativeEightOdd.colourable rotation.toRotationSystem core
    (EulerianSphere.ofSimple rotation sphere)
    (by simpa only [native_degree] using upper)
    (by simpa only [native_primal,native_degree] using remote)
    (by rw [odd_exact])
  simpa only [native_primal] using colour

end
end FourColor.NativeEightOddControl
