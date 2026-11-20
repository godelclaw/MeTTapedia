import MettapediaFourColor.FlippedSparseThetaControl
import MettapediaFourColor.SparseOddWheelAdmitted

/-!
# The flipped sparse control returns to the same admitted smaller sphere

Including the shared vertex in the joint theta removes the former two-star
cleanup. The literal quotient projects to the already constructed
twenty-three-vertex spherical triangulation. Actual edge witnesses give an
injective dart map preserving reversal. Every complete smaller colouring
reconstructs jointly through the new operation, with strict dart descent.
The smaller-map induction hypothesis remains explicit.
-/
namespace FourColor.FlippedSparseThetaAdmitted
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := SparseOddWheelAdmitted.V
abbrev graph := SparseOddWheelAdmitted.graph
abbrev core := SparseOddWheelAdmitted.core
abbrev rotation := SparseOddWheelAdmitted.rotation

def projection : FlippedSparseThetaControl.V → V := SparseOddWheelAdmitted.projection
def coordinates : V → FlippedSparseThetaControl.V := SparseOddWheelAdmitted.coordinates
def lift (a b : V) : FlippedSparseThetaControl.V := SparseOddWheelAdmitted.lift a b

theorem cluster_projection : ∀ v ∈ FlippedSparseThetaControl.cluster,
    projection v = core := by decide +kernel

theorem projected_edges : ∀ u v : FlippedSparseThetaControl.V,
    FlippedSparseThetaControl.graph.Adj u v →
      graph.Adj (projection u) (projection v) ∨
        u ∈ FlippedSparseThetaControl.cluster ∧ v ∈ FlippedSparseThetaControl.cluster :=
  by decide +kernel

theorem lifted_edges : ∀ a b : V, graph.Adj a b →
    FlippedSparseThetaControl.graph.Adj (lift a b) (lift b a) ∧
      projection (lift a b) = a ∧ projection (lift b a) = b := by decide +kernel

theorem edges_exact : ∀ a b : V, graph.Adj a b ↔ a ≠ b ∧
    ∃ u v : FlippedSparseThetaControl.V, FlippedSparseThetaControl.graph.Adj u v ∧
      projection u = a ∧ projection v = b := by
  intro a b
  constructor
  · intro edge
    exact ⟨edge.ne, lift a b, lift b a, lifted_edges a b edge⟩
  · rintro ⟨different, u, v, edge, left, right⟩
    rcases projected_edges u v edge with kept | ⟨hu,hv⟩
    · simpa only [left,right] using kept
    · exact (different (left.symm.trans ((cluster_projection u hu).trans
        ((cluster_projection v hv).symm.trans right)))).elim

def dartProjection (d : graph.Dart) : FlippedSparseThetaControl.graph.Dart :=
  ⟨(lift d.fst d.snd, lift d.snd d.fst), (lifted_edges d.fst d.snd d.adj).1⟩

theorem dart_projection_labels (d : graph.Dart) :
    projection (dartProjection d).fst = d.fst ∧
      projection (dartProjection d).snd = d.snd :=
  (lifted_edges d.fst d.snd d.adj).2

theorem dart_projection_injective : Function.Injective dartProjection := by
  intro a b same
  apply SimpleGraph.Dart.ext
  exact Prod.ext
    ((dart_projection_labels a).1.symm.trans
      ((congrArg (fun d => projection d.fst) same).trans (dart_projection_labels b).1))
    ((dart_projection_labels a).2.symm.trans
      ((congrArg (fun d => projection d.snd) same).trans (dart_projection_labels b).2))

theorem dart_projection_edge (d : graph.Dart) :
    dartProjection d.symm = (dartProjection d).symm := by
  apply SimpleGraph.Dart.ext
  rfl

theorem reconstruct (C : graph.Coloring Color) : FlippedSparseThetaControl.graph.Colorable 4 := by
  classical
  let value : FlippedSparseThetaControl.V → Color := C ∘ projection
  have constant (v) (inside : v ∈ FlippedSparseThetaControl.cluster) :
      value v = C core := congrArg C (cluster_projection v inside)
  have edges (u v) (edge : FlippedSparseThetaControl.graph.Adj u v) :
      value u ≠ value v ∨ u ∈ FlippedSparseThetaControl.cluster ∧
        v ∈ FlippedSparseThetaControl.cluster := by
    rcases projected_edges u v edge with kept | collapsed
    · exact Or.inl (C.valid kept)
    · exact Or.inr collapsed
  let quotientColour := SingleClusterQuotient.colouringOfField FlippedSparseThetaControl.cluster
    FlippedSparseThetaControl.graph (C core) value constant edges
  obtain ⟨whole, _⟩ := FlippedSparseThetaControl.reconstruct quotientColour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  exact ⟨FlippedSparseThetaControl.graph.recolorOfEmbedding e.toEmbedding whole⟩

theorem strict_darts : Nat.card rotation.toRotationSystem.D <
    Nat.card FlippedSparseThetaControl.rotation.toRotationSystem.D := by
  change Nat.card graph.Dart < Nat.card FlippedSparseThetaControl.graph.Dart
  simp only [Nat.card_eq_fintype_card, SparseOddWheelAdmitted.darts,
    FlippedSparseThetaControl.darts]
  decide

theorem operation : Function.Injective dartProjection ∧
    (∀ d : graph.Dart, dartProjection d.symm = (dartProjection d).symm) ∧
    Nat.card rotation.toRotationSystem.D <
      Nat.card FlippedSparseThetaControl.rotation.toRotationSystem.D ∧
    ∀ _colour : graph.Coloring Color, FlippedSparseThetaControl.graph.Colorable 4 :=
  ⟨dart_projection_injective, dart_projection_edge, strict_darts, reconstruct⟩

theorem supplied
    (smaller : NativeTwoSeamContinuation.Smaller
      FlippedSparseThetaControl.rotation.toRotationSystem) :
    FlippedSparseThetaControl.graph.Colorable 4 := by
  have colour := smaller rotation.toRotationSystem core
    (EulerianSphere.ofSimple rotation SparseOddWheelAdmitted.sphere)
    (by simpa only [SparseOddWheelAdmitted.native_degree] using SparseOddWheelAdmitted.minimum)
    (by simpa only [SparseOddWheelAdmitted.native_degree] using SparseOddWheelAdmitted.upper)
    (by simpa only [SparseOddWheelAdmitted.native_primal, SparseOddWheelAdmitted.native_degree]
      using SparseOddWheelAdmitted.remote)
    SparseOddWheelAdmitted.odd_budget
    (by simpa only [SparseOddWheelAdmitted.native_primal, SparseOddWheelAdmitted.native_degree]
      using SparseOddWheelAdmitted.low) strict_darts
  have old : graph.Colorable 4 := by simpa only [SparseOddWheelAdmitted.native_primal] using colour
  let e : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  exact reconstruct (graph.recolorOfEmbedding e.symm.toEmbedding old.some)

end
end FourColor.FlippedSparseThetaAdmitted
