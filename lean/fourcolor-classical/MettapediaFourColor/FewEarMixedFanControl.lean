import MettapediaFourColor.FewEarSubcubicObstruction
import MettapediaFourColor.FanHoleBatchWitness
import MettapediaFourColor.NativeEarBatchSupply

/-!
# The two-ear obstruction has a genuine mixed fan reduction

The retained cyclic rows are the old rows after deleting the two ears.
Four pentagonal and two hexagonal sites cancel the joint degree parity.
Only the six roots are supplied. The old spherical fan construction
produces the smaller map and one complete colouring restores the
independent centres and both ears.
-/

namespace FourColor.FewEarMixedFanControl

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere ExceptionalOverlap
open FanHoleSite FanHoleBatch

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev V := Fin 25

private def star (v : V) : List V :=
  (MixedDiamondControlData.sourceStar ⟨v.val,by omega⟩).filterMap fun w =>
    if below : w.val < 25 then some ⟨w.val,below⟩ else none

private theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
private theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
private theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))

private theorem edge_read :
    ∀ u v : V, graph.Adj u v ↔ FewEarSubcubicObstruction.child.Adj u v := by decide +kernel

private theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

private def outer : graph.Dart := ⟨(0,1),by decide +kernel⟩
def rotation := FiniteStarRotation.rotation star symmetric loopless steps outer

private def parent (v : V) : V :=
  ⟨(MixedDiamondControlData.sourceParent ⟨v.val,by omega⟩).val % 25,by omega⟩
private def rank (v : V) : ℕ := MixedDiamondControlData.sourceRank ⟨v.val,by omega⟩

private theorem descending : ∀ v : V, v ≠ 0 →
    parent v ∈ star v ∧ rank (parent v) < rank v := by decide +kernel

private theorem reaches : ∀ u : V, (star u).all (fun v => (star u).all (fun w =>
    decide (FiniteStarRotation.walk star u
      (((star u).idxOf w + (star u).length - (star u).idxOf v) % (star u).length) v = w))) =
    true := by decide +kernel

private theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

private theorem dart_count : Fintype.card graph.Dart = 138 := by
  rw [graph.dart_card_eq_sum_degrees]
  simp only [degree_length]
  decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation
    (by unfold Triangular; decide +kernel)
    (FiniteStarRotation.connected star symmetric loopless 0 parent rank descending)
    (FiniteStarRotation.cyclic star symmetric loopless steps outer reaches)
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [dart_count]; decide)

private def roots (i : Fin 6) : V × V :=
  ![(3,13),(10,2),(14,22),(16,6),(18,22),(20,24)] i

private def isHex (i : Fin 6) : Bool := i = 0 || i = 5
private theorem root_edge : ∀ i : Fin 6, graph.Adj (roots i).1 (roots i).2 := by decide +kernel
private def dart (i : Fin 6) : graph.Dart := ⟨roots i,root_edge i⟩

noncomputable section
attribute [local instance] Classical.propDecidable

abbrev R := rotation.toRotationSystem

private theorem native_degree (v : V) : degree R v = (star v).length := by
  rw [EulerianSimpleColouring.degree]
  exact (graph.degree_instance_independent v _ _).trans (degree_length v)

private theorem native_primal : rotationPrimalGraph R = graph := EulerianSimpleColouring.primal _ _

private theorem arity (i : Fin 6) :
    degree R (R.vertOf (dart i)) = FanHoleStencil.size (isHex i) := by
  change degree R (roots i).1 = _
  rw [native_degree]
  exact (by decide +kernel : ∀ j : Fin 6,
    (star (roots j).1).length = FanHoleStencil.size (isHex j)) i

private theorem neighbour_read (i : Fin 6) (j : Fin (FanHoleStencil.size (isHex i))) :
    FanHoleStar.neighbour R (dart i) j =
      FiniteStarRotation.walk star (roots i).1 j.val (roots i).2 :=
  (FiniteStarRotation.pow_reading star symmetric loopless steps outer j.val (dart i)).2

def sites (i : Fin 6) : Site R where
  hexagon := isHex i
  dart := dart i
  arity := arity i
  boundary := by
    intro j k same
    have allowed : FanHoleStencil.size (isHex i) = 5 ∨ FanHoleStencil.size (isHex i) = 6 := by
      cases isHex i <;> simp [FanHoleStencil.size]
    apply FanHoleStar.spoke_injective R (dart i) (ofSimple rotation sphere) (arity i) allowed
    exact SimpleGraph.Dart.ext _ _ (Prod.ext
      ((FanHoleStar.spoke_source R (dart i) j).trans
        (FanHoleStar.spoke_source R (dart i) k).symm) same)

private theorem separate : Independent R sites := by
  intro i j distinct
  change (roots i).1 ≠ (roots j).1 ∧ ¬ (rotationPrimalGraph R).Adj (roots i).1 (roots j).1
  rw [native_primal]
  exact (by decide +kernel : ∀ i j : Fin 6, i ≠ j →
    (roots i).1 ≠ (roots j).1 ∧ ¬ graph.Adj (roots i).1 (roots j).1) i j distinct

private def hit (u v : V) : ℕ := if u.val = v.val then 1 else 0

private def contribution (i : Fin 6) (v : V) : ℕ :=
  let n := FanHoleStencil.size (isHex i)
  hit (FiniteStarRotation.walk star (roots i).1 1 (roots i).2) v +
    hit (FiniteStarRotation.walk star (roots i).1 (n - 1) (roots i).2) v +
    hit (roots i).2 v * (n % 2)

private theorem contribution_eq (i : Fin 6) (v : V) :
    (sites i).contribution v = contribution i v := by
  have first : (1 : Fin (FanHoleStencil.size (isHex i))).val = 1 := by cases isHex i <;> decide
  have last : (-1 : Fin (FanHoleStencil.size (isHex i))).val =
      FanHoleStencil.size (isHex i) - 1 := by cases isHex i <;> decide
  change FanHoleStar.parityContribution (n := FanHoleStencil.size (isHex i)) R (dart i) v = _
  simp only [FanHoleStar.parityContribution,neighbour_read,first,last,Fin.val_zero,
    FiniteStarRotation.walk,contribution,hit,Fin.val_inj]
  by_cases same : (roots i).2 = v <;> simp [same]

private theorem cancel : Cancel sites := by
  intro v kept
  have away : ∀ i : Fin 6, v ≠ (roots i).1 := kept
  simp only [contribution_eq,native_degree]
  exact (by decide +kernel : ∀ v : V, (∀ i : Fin 6, v ≠ (roots i).1) →
    ((star v).length + ∑ i : Fin 6, contribution i v) % 2 = 0) v away

theorem reduction : ∃ out : ParityOutput R sites,
    Fintype.card out.rotation.D = 102 ∧
    ∃ C : (rotationPrimalGraph out.rotation).Coloring (Fin 3),
      ∀ v : ↥(Kept sites), out.reconstruct R sites separate C v.val =
        (C (out.retained.symm v)).castSucc := by
  obtain ⟨out⟩ := parity_output_exists R sites (ofSimple rotation sphere) separate
  have count := out.darts
  change Fintype.card out.rotation.D + 6 * Fintype.card (Fin 6) = Fintype.card graph.Dart at count
  rw [Fintype.card_fin,dart_count] at count
  obtain ⟨C⟩ := EulerianColouring.three_colourable out.rotation out.geometry
    (out.eulerian R sites cancel).even
  exact ⟨out,by omega,C,out.reconstruct_kept R sites separate C⟩

theorem colourable : graph.Colorable 4 := by
  obtain ⟨out,_,C,_⟩ := reduction
  rw [← native_primal]
  exact ⟨out.reconstruct R sites separate C⟩

theorem retained_child_excludes_packing (S : Finset V)
    (independent : ∀ u ∈ S, ∀ v ∈ S, ¬ graph.Adj u v)
    (degrees : ∀ x : SubcubicRimColouring.Retained 0 S,
      (SubcubicRimColouring.exterior graph 0 S).degree x ≤ 3) : False := by
  have same : graph = FewEarSubcubicObstruction.child :=
    SimpleGraph.ext (funext fun u => funext fun v => propext (edge_read u v))
  apply FewEarSubcubicObstruction.no_packing S (same ▸ independent)
  intro x
  rw [← same]
  exact ((SubcubicRimColouring.exterior graph 0 S).degree_instance_independent x _ _).trans_le
    (degrees x)

abbrev sourceGraph := MixedDiamondControlSource.graph
abbrev sourceMap := MixedDiamondControlSource.rotation.toRotationSystem

private def ears : Finset (Fin 27) := {25,26}

private theorem source_degrees (v : Fin 27) :
    degree sourceMap v = (MixedDiamondControlData.sourceStar v).length := by
  rw [EulerianSimpleColouring.degree]
  exact (sourceGraph.degree_instance_independent v _ _).trans
    (MixedDiamondControlSource.degree_length v)

theorem source_reduction : ∃ out : ParityOutput R sites,
    Fintype.card out.rotation.D = 102 ∧ Nat.card out.rotation.D < Nat.card sourceMap.D ∧
      sourceGraph.Colorable 4 := by
  have three : ∀ v ∈ ears, degree sourceMap v = 3 := by
    simp only [source_degrees]
    decide +kernel
  have apart : ∀ u ∈ ears, ∀ v ∈ ears, ¬ (rotationPrimalGraph sourceMap).Adj u v := by
    rw [EulerianSimpleColouring.primal]
    decide +kernel
  obtain ⟨F⟩ := NativeEarBatch.supplied sourceMap ears
    (ofSimple MixedDiamondControlSource.rotation MixedDiamondControlSource.sphere) three apart
  have retained_label (v : F.Vertex) : (F.vertexMap v).val < 25 := by
    by_contra later
    have last : (F.vertexMap v).val = 25 ∨ (F.vertexMap v).val = 26 := by
      have bound := (F.vertexMap v).isLt
      omega
    rcases last with a | b
    · exact F.survives v (by simp [ears,show F.vertexMap v = 25 from Fin.ext a])
    · exact F.survives v (by simp [ears,show F.vertexMap v = 26 from Fin.ext b])
  let chart (v : F.Vertex) : V := ⟨(F.vertexMap v).val,retained_label v⟩
  obtain ⟨out,count,C,_⟩ := reduction
  let kept := out.reconstruct R sites separate C
  let inside : (rotationPrimalGraph F.map).Coloring (Fin 4) :=
    .mk (fun v => kept (chart v)) (by
      intro a b edge
      apply kept.valid
      rw [native_primal]
      apply (edge_read (chart a) (chart b)).mpr
      change sourceGraph.Adj (F.vertexMap a) (F.vertexMap b)
      rw [← EulerianSimpleColouring.primal sourceGraph MixedDiamondControlSource.rotation]
      exact (F.adjacency a b).mp edge)
  obtain ⟨whole,_⟩ := F.reconstruct inside
  have parentSize : Fintype.card sourceMap.D = 150 := MixedDiamondControlSource.darts
  refine ⟨out,count,?_,?_⟩
  · simp only [Nat.card_eq_fintype_card,count,parentSize]
    decide
  · rw [← EulerianSimpleColouring.primal sourceGraph MixedDiamondControlSource.rotation]
    exact ⟨whole⟩

end
end FourColor.FewEarMixedFanControl
