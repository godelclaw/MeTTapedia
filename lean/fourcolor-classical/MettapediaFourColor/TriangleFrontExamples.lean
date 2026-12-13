import MettapediaFourColor.OriginalMatchedWheelColouring
import MettapediaFourColor.TriangleFrontZone
import MettapediaFourColor.FewEarSubcubicExamples

/-!
# A single propagation for a five/six source and its changed diagonal

The 32 vertices come from the bent face-centre refinement. Restoring
the edge 20–24 instead of 0–5 recovers the original five/six source
from the actual one-ear control. The visits scan all labels in numerical
order. Neither the order within a pass nor the output colours are inputs.
-/
namespace FourColor.TriangleFrontExamples

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap TriangleFront

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 32

def star (v : V) : List V :=
  match v.val with
  | 0 => [12,2,28,24,20,16]
  | 5 => [20,24,25,22,21]
  | 20 => [0,24,5,21,4,16]
  | 24 => [0,28,6,25,5,20]
  | _ => (FewEarSubcubicExamples.star false ⟨v.val,by change v.val < 33; omega⟩).filterMap
      (fun x => if lt : x.val < 32 then some ⟨x.val,lt⟩ else none)

private theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
private theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
private theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))

private theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

private def outer : graph.Dart := ⟨(0,12),by decide +kernel⟩
def rotation := FiniteStarRotation.rotation star symmetric loopless steps outer

private def parent (v : V) : V :=
  if v = 5 then 20 else
  ⟨((FewEarSubcubicExamples.mainParentBytes false).data[v.val]?.getD 0).toNat % 32,by omega⟩
private def rank (v : V) : ℕ :=
  if v = 5 then 2 else if v = 22 then 3 else if v = 23 then 4 else
  ((FewEarSubcubicExamples.mainRankBytes false).data[v.val]?.getD 0).toNat

private theorem descending : ∀ v : V, v ≠ 0 →
    parent v ∈ star v ∧ rank (parent v) < rank v := by decide +kernel

private theorem reaches : ∀ u : V, (star u).all (fun v => (star u).all (fun w =>
    decide (FiniteStarRotation.walk star u
      (((star u).idxOf w + (star u).length - (star u).idxOf v) % (star u).length) v = w))) =
    true := by decide +kernel

private theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

private theorem dart_count : Fintype.card graph.Dart = 180 := by
  rw [graph.dart_card_eq_sum_degrees]
  simp only [degree_length]
  decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation
    (by unfold Triangular; decide +kernel)
    (FiniteStarRotation.connected star symmetric loopless 0 parent rank descending)
    (FiniteStarRotation.cyclic star symmetric loopless steps outer reaches)
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [dart_count]; decide)

theorem degrees (v : V) : graph.degree v = 5 ∨ graph.degree v = 6 := by
  rw [degree_length]
  exact (by decide +kernel : ∀ u : V, (star u).length = 5 ∨ (star u).length = 6) v

def sites : Finset V := {15,16,22,24,27}
def seed : Seed graph sites where
  vertex := ![1,23,19]
  kept := by decide +kernel
  triangle := by decide +kernel

def scans (n : ℕ) := (List.replicate n (List.finRange 32)).flatten
def front := Sweep.run seed star (scans 9)

private theorem covers : ∀ v : V, v ∉ sites → (front.lookup v).isSome = true := by
  decide +kernel

private theorem proper : ∀ x y : V, x ∉ sites → y ∉ sites →
    graph.Adj x y → front.lookup x ≠ front.lookup y := by decide +kernel

theorem complete : (¬ Clash seed) ∧ (¬ Residue seed) ∧ ∀ v, v ∉ sites → Lit seed v :=
  Sweep.complete seed star (fun _ _ h => h) (scans 9) covers proper

/-- Even the same number of independent hexagons hitting every pentagon,
with a single adjacent substitution, need not work. -/
def cover (S : Finset V) : Prop :=
  S.card = 5 ∧ Independent graph S ∧ (∀ x ∈ S, graph.degree x = 6) ∧
  ∀ y, graph.degree y = 5 → ∃ x ∈ S, graph.Adj x y

def other : Finset V := {15,16,22,24,26}
def otherSeed : Seed graph other where
  vertex := ![1,23,19]
  kept := by decide +kernel
  triangle := by decide +kernel

theorem covers_both : cover sites ∧ cover other ∧ graph.Adj 26 27 := by
  simp only [cover,Independent,degree_length]
  decide +kernel

theorem clash : Clash otherSeed :=
  Sweep.collision otherSeed star (fun _ _ h => h) (scans 3) 14 17
    (by decide +kernel) (by decide +kernel)

theorem impossible : ¬ (Outside graph other).Colorable 3 :=
  excludes otherSeed clash (Finset.Subset.refl _)

theorem advances : ¬ Stalled graph := by
  intro stall
  have blocked := stall sites covers_both.1.2.1
    ⟨⟨(15,1),by decide +kernel⟩,by change (15 : V) ∈ sites; decide +kernel⟩ seed
  exact blocked.elim complete.1 complete.2.1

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

/-- Both alternative diagonals may be imposed on the same retained field.
Only those edits that are spherical are used as map operations. -/
def added (x y : V) : Prop :=
  (x = 0 ∧ (y = 4 ∨ y = 5)) ∨ (y = 0 ∧ (x = 4 ∨ x = 5))

instance : DecidableRel added := fun _ _ => by unfold added; infer_instance

theorem shared :
    ∃ c : graph.Coloring (Fin 4), (∀ v ∈ sites, c v = 3) ∧
      ∀ x y, added x y → c x ≠ c y := by
  obtain ⟨C⟩ := retained seed complete.1 complete.2.1
  obtain ⟨c,_,sitesRead,all⟩ := simultaneously seed C
  have independent := covers_both.1.2.1
  have compatible : Compatible seed graph := ⟨independent,fun _ _ _ _ e => Or.inl e⟩
  refine ⟨.mk c (fun e => all graph compatible _ _ e),sitesRead,?_⟩
  let H : SimpleGraph V := {
    Adj := added
    symm := ⟨fun _ _ h => Or.symm h⟩
    loopless := ⟨by decide +kernel⟩ }
  have hits : ∀ x y : V, added x y → ∃ i j,
      front.lookup x = some i ∧ front.lookup y = some j ∧ i ≠ j := by decide +kernel
  have good : Compatible seed H := by
    refine ⟨?_,?_⟩
    · exact (by decide +kernel : ∀ x ∈ sites, ∀ y ∈ sites, ¬ added x y)
    intro x y _ _ edge
    obtain ⟨i,j,a,b,ne⟩ := hits x y edge
    have valid := Sweep.sound seed star (fun _ _ h => h) (scans 9)
    exact Or.inr ⟨i,j,Sweep.read_lookup seed valid a,Sweep.read_lookup seed valid b,ne⟩
  exact all H good

def zone : Finset V := sites ∪ other

private def start : Seed graph zone where
  vertex := ![1,23,19]
  kept := by decide +kernel
  triangle := by decide +kernel

theorem selected (X : Finset V) : Supports graph X ∧ X ⊆ zone ↔ X = sites := by
  constructor
  · rintro ⟨possible,inside⟩
    have sub := (Sweep.trim_iff start star (scans 7) (fun _ _ h => h) possible).mp inside
    rw [show Sweep.trim start star (scans 7) = sites by decide +kernel] at sub
    apply Sweep.unique_support seed star (scans 9) (fun _ _ h => h) possible sub
    decide +kernel
  · rintro rfl
    exact ⟨⟨covers_both.1.2.1,retained seed complete.1 complete.2.1⟩,by decide +kernel⟩

open GoertzelV24FaceDualConnectedness NativeThreeFringeSupply

abbrev Parent := FewEarSubcubicExamples.graph false
private def chart (v : FewEarSubcubicExamples.V false) : V := ⟨v.val % 32,by omega⟩

theorem parent_readback :
    ∃ (C : graph.Coloring (Fin 4)) (full : Parent.Coloring (Fin 4)),
      (∀ v ∈ sites, C v = 3) ∧ (∀ x y, added x y → C x ≠ C y) ∧
      ∀ v, v ∉ FewEarSubcubicExamples.ears false → full v = C (chart v) := by
  obtain ⟨C,restore,both⟩ := shared
  obtain ⟨F⟩ := FewEarSubcubicExamples.ear_deletion false
  have outside (v : F.Vertex) : F.vertexMap v ∉ FewEarSubcubicExamples.ears false := by
    rw [← FewEarSubcubicExamples.ear_set]
    exact F.survives v
  have edges : ∀ x y, x ∉ FewEarSubcubicExamples.ears false →
      y ∉ FewEarSubcubicExamples.ears false → Parent.Adj x y →
        graph.Adj (chart x) (chart y) ∨ added (chart x) (chart y) := by decide +kernel
  let inside : (rotationPrimalGraph F.map).Coloring (Fin 4) :=
    .mk (fun v => C (chart (F.vertexMap v))) (by
      intro a b e
      have old := (F.adjacency a b).mp e
      rw [EulerianSimpleColouring.primal] at old
      exact (edges _ _ (outside a) (outside b) old).elim C.valid (both _ _))
  obtain ⟨whole,values⟩ := F.reconstruct inside
  let full : Parent.Coloring (Fin 4) := .mk whole (by
    intro a b e
    apply whole.valid
    rw [EulerianSimpleColouring.primal]
    exact e)
  refine ⟨C,full,restore,both,?_⟩
  intro v hv
  rw [← FewEarSubcubicExamples.ear_set] at hv
  obtain ⟨w,rfl⟩ := F.covers v hv
  exact values w

end FourColor.TriangleFrontExamples
