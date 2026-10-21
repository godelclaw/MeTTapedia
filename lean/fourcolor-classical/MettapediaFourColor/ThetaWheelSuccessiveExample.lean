import MettapediaFourColor.ThetaWheelFiveSevenExample
import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.FiniteWheelGeometry
import MettapediaFourColor.ThetaWheelCarrierRepair

/-!
# A second actual coupled-rim reduction after the first contraction

Complete cyclic stars describe the literal first quotient of the 72-vertex
sphere. The second coupled-rim occurrence survives on this changed graph. The geometric occurrence, connected cluster and exterior
are checked independently of colouring. The general theta theorem then
reconstructs from every complete colouring of its planar smaller carrier.
-/

namespace FourColor.ThetaWheelSuccessiveExample

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

set_option maxRecDepth 65536
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

noncomputable section

abbrev V := Fin 53

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[1, 38, 39, 2, 40, 41, 3, 42, 43, 4, 44, 45, 5, 46, 47, 6, 48, 49, 7, 50, 51, 8, 52, 37]
  | 1 => ByteArray.mk #[0, 37, 38]
  | 2 => ByteArray.mk #[0, 39, 40]
  | 3 => ByteArray.mk #[0, 41, 42]
  | 4 => ByteArray.mk #[0, 43, 44]
  | 5 => ByteArray.mk #[0, 45, 46]
  | 6 => ByteArray.mk #[0, 47, 48]
  | 7 => ByteArray.mk #[0, 49, 50]
  | 8 => ByteArray.mk #[0, 51, 52]
  | 9 => ByteArray.mk #[10, 11, 15, 24, 16, 12]
  | 10 => ByteArray.mk #[9, 12, 20, 21, 13, 11]
  | 11 => ByteArray.mk #[9, 10, 13, 14, 15]
  | 12 => ByteArray.mk #[9, 16, 17, 18, 19, 20, 10]
  | 13 => ByteArray.mk #[10, 21, 29, 22, 14, 11]
  | 14 => ByteArray.mk #[11, 13, 22, 30, 23, 15]
  | 15 => ByteArray.mk #[9, 11, 14, 23, 31, 24]
  | 16 => ByteArray.mk #[9, 24, 32, 25, 17, 12]
  | 17 => ByteArray.mk #[12, 16, 25, 33, 26, 18]
  | 18 => ByteArray.mk #[12, 17, 26, 34, 27, 19]
  | 19 => ByteArray.mk #[12, 18, 27, 35, 28, 20]
  | 20 => ByteArray.mk #[10, 12, 19, 28, 36, 21]
  | 21 => ByteArray.mk #[10, 20, 36, 37, 52, 29, 13]
  | 22 => ByteArray.mk #[13, 29, 51, 50, 30, 14]
  | 23 => ByteArray.mk #[14, 30, 49, 48, 31, 15]
  | 24 => ByteArray.mk #[9, 15, 31, 47, 46, 32, 16]
  | 25 => ByteArray.mk #[16, 32, 45, 44, 33, 17]
  | 26 => ByteArray.mk #[17, 33, 43, 42, 34, 18]
  | 27 => ByteArray.mk #[18, 34, 41, 40, 35, 19]
  | 28 => ByteArray.mk #[19, 35, 39, 38, 36, 20]
  | 29 => ByteArray.mk #[13, 21, 52, 51, 22]
  | 30 => ByteArray.mk #[14, 22, 50, 49, 23]
  | 31 => ByteArray.mk #[15, 23, 48, 47, 24]
  | 32 => ByteArray.mk #[16, 24, 46, 45, 25]
  | 33 => ByteArray.mk #[17, 25, 44, 43, 26]
  | 34 => ByteArray.mk #[18, 26, 42, 41, 27]
  | 35 => ByteArray.mk #[19, 27, 40, 39, 28]
  | 36 => ByteArray.mk #[20, 28, 38, 37, 21]
  | 37 => ByteArray.mk #[0, 52, 21, 36, 38, 1]
  | 38 => ByteArray.mk #[0, 1, 37, 36, 28, 39]
  | 39 => ByteArray.mk #[0, 38, 28, 35, 40, 2]
  | 40 => ByteArray.mk #[0, 2, 39, 35, 27, 41]
  | 41 => ByteArray.mk #[0, 40, 27, 34, 42, 3]
  | 42 => ByteArray.mk #[0, 3, 41, 34, 26, 43]
  | 43 => ByteArray.mk #[0, 42, 26, 33, 44, 4]
  | 44 => ByteArray.mk #[0, 4, 43, 33, 25, 45]
  | 45 => ByteArray.mk #[0, 44, 25, 32, 46, 5]
  | 46 => ByteArray.mk #[0, 5, 45, 32, 24, 47]
  | 47 => ByteArray.mk #[0, 46, 24, 31, 48, 6]
  | 48 => ByteArray.mk #[0, 6, 47, 31, 23, 49]
  | 49 => ByteArray.mk #[0, 48, 23, 30, 50, 7]
  | 50 => ByteArray.mk #[0, 7, 49, 30, 22, 51]
  | 51 => ByteArray.mk #[0, 50, 22, 29, 52, 8]
  | 52 => ByteArray.mk #[0, 8, 51, 29, 21, 37]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 53,by omega⟩

theorem byte_bounds : ∀ v : V, (encodedRow v).data.toList.all
    (fun b => decide (b.toNat < 53)) = true := by decide +kernel

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0,1),by decide +kernel⟩
def rotation := FiniteStarRotation.rotation star symmetric loopless steps outer

theorem reaches : ∀ u : V, (star u).all (fun v => (star u).all (fun w =>
    decide (FiniteStarRotation.walk star u
      (((star u).idxOf w + (star u).length - (star u).idxOf v) %
        (star u).length) v = w))) = true := by
  intro u
  fin_cases u <;> decide +kernel

theorem cyclic : rotation.IsVertexwiseCyclic :=
  FiniteStarRotation.cyclic star symmetric loopless steps outer reaches

theorem triangular : Triangular rotation := by
  unfold Triangular
  decide +kernel

def parent : V → V := ![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 21, 10,
    10, 21, 23, 24, 25, 26, 27, 28, 21, 37, 50, 48,
    46, 44, 42, 40, 38, 51, 49, 47, 45, 43, 41, 39,
    37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0
  ]
def rank : V → ℕ := ![
    0, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 4,
    4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1
  ]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v := by
  decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 306 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

abbrev Index := ThetaWheelListRepair.Vertex 2 4

def petal : Index → V
  | .inl false => 9
  | .inl true => 10
  | .inr (.inl i) => ![15, 14, 13] i
  | .inr (.inr i) => ![16, 17, 18, 19, 20] i

def embedding : ThetaWheelListRepair.graph 2 4 ↪g graph where
  toFun := petal
  inj' := by decide +kernel
  map_rel_iff' := by decide +kernel

def cluster : Set V := {v | 9 ≤ v.val ∧ v.val < 29}
instance : DecidablePred (· ∈ cluster) := fun v => inferInstanceAs (Decidable (9 ≤ v.val ∧ v.val < 29))
instance : DecidablePred (· ∈ Set.range embedding) := by
  intro v
  change Decidable (∃ i : Index, embedding i = v)
  infer_instance

def clusterParent : V → V := ![
    9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
    9, 10, 11, 9, 9, 12, 12, 12, 10, 10, 13, 15,
    9, 16, 17, 18, 20, 9, 9, 9, 9, 9, 9, 9,
    9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
    9, 9, 9, 9, 9
  ]
def clusterRank : V → ℕ := ![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
    1, 2, 2, 1, 1, 2, 2, 2, 2, 2, 3, 2,
    1, 2, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0
  ]

theorem cluster_parents : ∀ v : V, v ∈ cluster → clusterParent v ∈ cluster ∧
    (v ≠ 9 → graph.Adj v (clusterParent v) ∧ clusterRank (clusterParent v) < clusterRank v) := by
  decide +kernel

theorem cluster_connected : (graph.induce cluster).Connected := by
  let root : cluster := ⟨9,by decide +kernel⟩
  let parent' (v : cluster) : cluster := ⟨clusterParent v.val,(cluster_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => clusterRank v.val)
  intro v different
  exact (cluster_parents v.val v.property).2 (fun same => different (Subtype.ext same))

def upperFree : Fin (2 + 1) → V := ![31, 30, 29]
def lowerFree : Fin (4 + 1) → V := ![32, 33, 34, 35, 36]

def occurrence : ThetaWheelOccurrence.Data graph where
  p := 2
  q := 4
  petal := embedding
  cluster := cluster
  active_inside := by decide +kernel
  cluster_connected := cluster_connected
  rigid_independent := by decide +kernel
  upper_free := upperFree
  lower_free := lowerFree
  upper_free_outside := by decide +kernel
  lower_free_outside := by decide +kernel
  upper_free_adj := by decide +kernel
  lower_free_adj := by decide +kernel
  junction_ports := by decide +kernel
  upper_ports := by decide +kernel
  lower_ports := by decide +kernel

def exteriorParent : V → V := ![
    47, 0, 0, 0, 0, 0, 47, 0, 0, 31, 31, 31,
    31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31,
    31, 31, 31, 31, 31, 51, 49, 31, 46, 43, 41, 39,
    37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 31,
    31, 48, 0, 0, 0
  ]
def exteriorRank : V → ℕ := ![
    2, 3, 3, 3, 3, 3, 2, 3, 3, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 4, 3, 0, 3, 4, 4, 4,
    4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1,
    1, 2, 3, 3, 3
  ]

theorem exterior_parents : ∀ v : V, v ∉ cluster → exteriorParent v ∉ cluster ∧
    (v ≠ 31 → graph.Adj v (exteriorParent v) ∧
      exteriorRank (exteriorParent v) < exteriorRank v) := by decide +kernel

theorem exterior_connected : (graph.induce clusterᶜ).Connected := by
  let root : {v : V // v ∉ cluster} := ⟨31,by decide +kernel⟩
  let parent' (v : {v : V // v ∉ cluster}) : {v : V // v ∉ cluster} := ⟨exteriorParent v.val,
    (exterior_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => exteriorRank v.val)
  intro v different
  exact (exterior_parents v.val v.property).2 (fun same => different (Subtype.ext same))

def baseColour : V → Color := ![
    Color.c0, Color.c3, Color.c3, Color.c3, Color.c3, Color.c3, Color.c3, Color.c3,
    Color.c3, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0,
    Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0,
    Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c3, Color.c3, Color.c3,
    Color.c3, Color.c3, Color.c3, Color.c3, Color.c3, Color.c1, Color.c2, Color.c1,
    Color.c2, Color.c1, Color.c2, Color.c1, Color.c2, Color.c1, Color.c2, Color.c1,
    Color.c2, Color.c1, Color.c2, Color.c1, Color.c2
  ]

theorem colour_constant : ∀ v : V, v ∈ cluster → baseColour v = 0 := by decide +kernel

theorem coloured_edges : ∀ u v : V, graph.Adj u v →
    baseColour u ≠ baseColour v ∨ u ∈ cluster ∧ v ∈ cluster := by decide +kernel

def colouring : occurrence.source.Coloring Color :=
  SingleClusterQuotient.colouringOfField cluster graph 0 baseColour colour_constant coloured_edges

theorem reconstructs : ∃ full : graph.Coloring Color,
    ∀ v, v ∉ occurrence.active → full v = colouring (occurrence.quotient v) :=
  ThetaWheelJointRepair.reconstruct occurrence colouring

theorem native_reduction :
    Hypermap.PlanarBridgelessPlainPrecubic
      (QuotientDartGeometry.carrier rotation triangular occurrence.quotient).dual ∧
      Nat.card {d : graph.Dart // QuotientDartGeometry.keep occurrence.quotient d} <
          Nat.card graph.Dart :=
  ThetaWheelCarrierRepair.smaller_admissible rotation triangular sphere occurrence exterior_connected


abbrev First := ThetaWheelFiveSevenExample.occurrence
abbrev OldV := ThetaWheelFiveSevenExample.V
abbrev oldGraph := ThetaWheelFiveSevenExample.graph

def quotientIndex (x : First.Vertex) : V :=
  match x with
  | none => 0
  | some v => ⟨v.val.val - 19,by
      have outside := v.property
      change ¬ v.val.val < 20 at outside
      have bound := v.val.isLt
      change v.val.val < 72 at bound
      omega⟩

def inverseIndex (x : V) : First.Vertex :=
  if zero : x.val = 0 then none
  else some ⟨⟨x.val + 19,by omega⟩,by change ¬ x.val + 19 < 20; omega⟩

def indexEquiv : First.Vertex ≃ V where
  toFun := quotientIndex
  invFun := inverseIndex
  left_inv := by
    rintro (_ | v)
    · rfl
    · have outside := v.property
      change ¬ v.val.val < 20 at outside
      have nonzero : v.val.val - 19 ≠ 0 := by omega
      simp only [quotientIndex,inverseIndex,dite_eq_right nonzero,Option.some.injEq]
      apply Subtype.ext
      apply Fin.ext
      change v.val.val - 19 + 19 = v.val.val
      omega
  right_inv x := by
    by_cases zero : x.val = 0
    · have value : x = 0 := Fin.ext zero
      subst x
      rfl
    · simp only [inverseIndex,dite_eq_right zero,quotientIndex]
      apply Fin.ext
      change x.val + 19 - 19 = x.val
      omega

def originalIndex (v : OldV) : V := if v.val < 20 then 0 else ⟨v.val - 19,by omega⟩

theorem index_quotient (v : OldV) : quotientIndex (First.quotient v) = originalIndex v := by
  by_cases inside : v.val < 20
  · rw [First.quotient_inside inside]
    simp only [quotientIndex,originalIndex,ite_eq_left inside]
  · have value := SingleClusterQuotient.quotient_outside First.cluster inside
    change First.quotient v = some ⟨v,inside⟩ at value
    rw [value]
    simp only [quotientIndex,originalIndex,ite_eq_right inside]

def liftCenter : V → OldV := ![
    0, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17,
    18, 18, 19, 19, 12
  ]

def edgeLift (x y : V) : OldV :=
  if x.val = 0 then liftCenter y else ⟨x.val + 19,by omega⟩

theorem original_edges : ∀ u v : OldV, oldGraph.Adj u v →
    originalIndex u = originalIndex v ∨ graph.Adj (originalIndex u) (originalIndex v) := by
  decide +kernel

theorem lifted_edges : ∀ u v : V, graph.Adj u v →
    oldGraph.Adj (edgeLift u v) (edgeLift v u) ∧
      originalIndex (edgeLift u v) = u ∧ originalIndex (edgeLift v u) = v := by
  decide +kernel

/-- Suppressing parallel retained edges preserves precisely the complete
simple-graph quotient, not an independently selected colouring relation. -/
def sourceIso : First.source ≃g graph where
  toEquiv := indexEquiv
  map_rel_iff' := by
    intro u v
    constructor
    · intro edge
      have lifts := lifted_edges (quotientIndex u) (quotientIndex v) edge
      let x := edgeLift (quotientIndex u) (quotientIndex v)
      let y := edgeLift (quotientIndex v) (quotientIndex u)
      have left : First.quotient x = u := indexEquiv.injective
        ((index_quotient x).trans lifts.2.1)
      have right : First.quotient y = v := indexEquiv.injective
        ((index_quotient y).trans lifts.2.2)
      have actual := SimpleGraph.map_adj_apply' lifts.1
        (show First.quotient x ≠ First.quotient y from
          fun same => edge.ne (congrArg quotientIndex (left.symm.trans (same.trans right))))
      change (oldGraph.map First.quotient).Adj u v
      change (oldGraph.map First.quotient).Adj (First.quotient x) (First.quotient y) at actual
      rw [left,right] at actual
      exact actual
    · rintro ⟨different,x,y,edge,left,right⟩
      rcases original_edges x y edge with same | actual
      · have eq : quotientIndex u = quotientIndex v := by
          rw [← left,← right,index_quotient,index_quotient]
          exact same
        exact (different (indexEquiv.injective eq)).elim
      · change graph.Adj (quotientIndex u) (quotientIndex v)
        rw [← left,← right,index_quotient,index_quotient]
        exact actual

/-- Every complete colouring after the second reduction reconstructs the
intermediate map and then the original 72-vertex sphere. -/
theorem two_step_reconstruct (C : occurrence.source.Coloring Color) :
    ∃ middle : graph.Coloring Color, ∃ full : oldGraph.Coloring Color,
      (∀ v, v ∉ occurrence.active → middle v = C (occurrence.quotient v)) ∧
      (∀ v, v ∉ First.active → full v = middle (quotientIndex (First.quotient v))) := by
  obtain ⟨middle,second⟩ := ThetaWheelJointRepair.reconstruct occurrence C
  let oldColour : First.source.Coloring Color := middle.comp sourceIso.toHom
  obtain ⟨full,first⟩ := ThetaWheelJointRepair.reconstruct First oldColour
  exact ⟨middle,full,second,first⟩

theorem actual_dart_descent :
    Fintype.card graph.Dart < Fintype.card oldGraph.Dart := by
  rw [darts,ThetaWheelFiveSevenExample.darts]
  decide +kernel

theorem new_degree_three : ∃ v : V, graph.degree v = 3 := by
  simp_rw [degree_length]
  decide +kernel

end
end FourColor.ThetaWheelSuccessiveExample
