import MettapediaFourColor.ContactBelt
import MettapediaFourColor.ContactSelection
import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.TriangularRotationSphere

/-!
# A sharp obstruction to choosing a centre by clique contacts

Rotation from the dual output of Gunnar Brinkmann's fullgen (plantri 5.8,
order 32, fourth rotation, code 7). The checks use just these cyclic lists. No completeness
or correctness property of the generator is assumed.
-/
namespace FourColor.EighteenContact
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
abbrev V := Fin 18
def star : V → List V :=
  ![[1,2,3,4,5],
    [0,5,6,7,8,2],
    [0,1,8,9,3],
    [0,2,9,10,4],
    [0,3,10,11,12,5],
    [0,4,12,13,6,1],
    [1,5,13,14,7],
    [1,6,14,15,16,8],
    [1,7,16,9,2],
    [2,8,16,10,3],
    [3,9,16,11,4],
    [4,10,16,15,17,12],
    [4,11,17,13,5],
    [5,12,17,14,6],
    [6,13,17,15,7],
    [7,14,17,11,16],
    [7,15,11,10,9,8],
    [11,15,14,13,12]]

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
  ![1,0,0,0,0,0,1,1,1,2,3,4,4,5,6,7,7,11]

private theorem descending : ∀ v : V, v ≠ 0 →
    parent v ∈ star v ∧ (parent v).val < v.val := by decide +kernel

private theorem reaches : ∀ u : V, (star u).all (fun v => (star u).all (fun w =>
    decide (FiniteStarRotation.walk star u
      (((star u).idxOf w + (star u).length - (star u).idxOf v) % (star u).length) v = w))) =
    true := by decide +kernel

private theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

private theorem dart_count : Fintype.card graph.Dart = 96 := by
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

theorem contact (v : V) : ∃ w, graph.Adj v w ∧ graph.degree w = 6 := by
  simp only [degree_length]
  exact (by decide +kernel : ∀ a : V, ∃ w, graph.Adj a w ∧ (star w).length = 6) v

/-- Each six has an isolated five on its rim, so it admits no pair matching. -/
private theorem isolated (x : V) (six : graph.degree x = 6) :
    ∃ y, graph.Adj x y ∧ graph.degree y = 5 ∧
      ∀ z, graph.Adj x z → graph.Adj y z → graph.degree z = 6 := by
  rw [degree_length] at six
  simp only [degree_length]
  exact (by decide +kernel : ∀ a : V, (star a).length = 6 →
    ∃ b, graph.Adj a b ∧ (star b).length = 5 ∧
      ∀ z, graph.Adj a z → graph.Adj b z → (star z).length = 6) x six

open EvenWheelBoundaryReading
open Fin.NatCast Fin.CommRing

theorem no_matched_six : ¬ OriginalMatchedWheelColouring.HasMatchedSix rotation := by
  rintro ⟨d,six,pairs,_,profile⟩
  obtain ⟨y,edge,five,alone⟩ := isolated _ six
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers rotation d sphere.cyclic six edge
  change graph.degree (petal rotation d (n := 1) i) = 5 at five
  have tri : Triangular rotation :=
    EulerianDartGeometry.triangular rotation.toRotationSystem
      (EulerianSphere.ofSimple rotation sphere)
  have link (j : Index 1) : graph.Adj (petal rotation d j) (petal rotation d (j + 1)) :=
    (base rotation d sphere.cyclic (n := 1) six tri j).adj
  have ring (j : Index 1) : graph.degree (petal rotation d j) =
      if j ∈ pairs ∨ j - 1 ∈ pairs then 5 else 6 := profile j
  rw [ring i] at five
  split at five
  · rename_i h
    rcases h with left | right
    · have val := alone _ (petal_adjacent rotation d (i + 1)) (link i)
      rw [ring,ite_eq_left (Or.inr (by simpa only [add_sub_cancel_right] using left))] at val
      contradiction
    · have touch := (link (i - 1)).symm
      rw [sub_add_cancel] at touch
      have val := alone _ (petal_adjacent rotation d (i - 1)) touch
      rw [ring,ite_eq_left (Or.inl right)] at val
      contradiction
  · contradiction

open ContactBelt
def ring : Fin 6 → V := ![1,5,4,11,16,7]

def site : V → Site 6 :=
  ![.shared, .centre 0, .tip 0, .tip 2, .centre 2, .centre 1, .shared, .centre 5,
    .shared, .tip 4, .shared, .centre 3, .shared, .tip 1, .tip 5, .shared, .centre 4, .tip 3]

theorem ring_exact (x : V) : graph.degree x = 6 ↔ ∃ i, ring i = x := by
  rw [degree_length]
  exact (by decide +kernel : ∀ a : V, (star a).length = 6 ↔ ∃ i, ring i = a) x

theorem stuck : ∀ x, graph.degree x = 6 → ContactSelection.Split graph x := by
  intro x hx
  obtain ⟨i,rfl⟩ := (ring_exact x).mp hx
  refine ⟨ring (i-1),ring (i+1),?_⟩
  simp only [degree_length]
  fin_cases i <;> decide +kernel

def frame : Frame graph 6 where
  period := by decide
  ring := ring
  site := site
  centres := by decide +kernel
  exact_centres := by decide +kernel
  cycle := by decide +kernel
  attached := by decide +kernel
  shared := by decide +kernel
  loss := ⟨0,rfl⟩
  edges := by decide +kernel

/-- All six unordered pairs have witnesses among consecutive ring edges
and the three contacts at vertex zero. -/
theorem all_pairs : ∀ a b, a ≠ b → Touch graph (role ∘ frame.site) a b := by
  unfold Touch
  decide +kernel

theorem palette {B : Type} (name : Fin 4 → B) :
    (∀ x y, graph.Adj x y → name (role (frame.site x)) ≠ name (role (frame.site y))) ↔
      Function.Injective name :=
  palette_iff frame name all_pairs

theorem smaller : Nat.card (graph.induce (removed frame)ᶜ).Dart < Nat.card graph.Dart :=
  strict_darts frame

theorem colourable : graph.Colorable 4 := ContactBelt.colourable frame

end FourColor.EighteenContact
