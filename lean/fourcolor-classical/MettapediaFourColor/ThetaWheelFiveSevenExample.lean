import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.FiniteWheelGeometry
import MettapediaFourColor.ThetaWheelCarrierRepair

/-!
# A coupled 5/7 odd-wheel spherical consumer

Complete cyclic stars describe a spherical graph containing two touching
odd-wheel rims. The geometric occurrence, connected cluster and exterior
are checked independently of colouring. The general theta theorem then
reconstructs from every complete colouring of its planar smaller carrier.
-/

namespace FourColor.ThetaWheelFiveSevenExample

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

set_option maxRecDepth 65536
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

noncomputable section

abbrev V := Fin 72

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[1, 2, 6, 15, 7, 3]
  | 1 => ByteArray.mk #[0, 3, 11, 12, 4, 2]
  | 2 => ByteArray.mk #[0, 1, 4, 5, 6]
  | 3 => ByteArray.mk #[0, 7, 8, 9, 10, 11, 1]
  | 4 => ByteArray.mk #[1, 12, 20, 13, 5, 2]
  | 5 => ByteArray.mk #[2, 4, 13, 21, 14, 6]
  | 6 => ByteArray.mk #[0, 2, 5, 14, 22, 15]
  | 7 => ByteArray.mk #[0, 15, 23, 16, 8, 3]
  | 8 => ByteArray.mk #[3, 7, 16, 24, 17, 9]
  | 9 => ByteArray.mk #[3, 8, 17, 25, 18, 10]
  | 10 => ByteArray.mk #[3, 9, 18, 26, 19, 11]
  | 11 => ByteArray.mk #[1, 3, 10, 19, 27, 12]
  | 12 => ByteArray.mk #[1, 11, 27, 71, 56, 20, 4]
  | 13 => ByteArray.mk #[4, 20, 57, 58, 21, 5]
  | 14 => ByteArray.mk #[5, 21, 59, 60, 22, 6]
  | 15 => ByteArray.mk #[0, 6, 22, 61, 62, 23, 7]
  | 16 => ByteArray.mk #[7, 23, 63, 64, 24, 8]
  | 17 => ByteArray.mk #[8, 24, 65, 66, 25, 9]
  | 18 => ByteArray.mk #[9, 25, 67, 68, 26, 10]
  | 19 => ByteArray.mk #[10, 26, 69, 70, 27, 11]
  | 20 => ByteArray.mk #[4, 12, 56, 57, 13]
  | 21 => ByteArray.mk #[5, 13, 58, 59, 14]
  | 22 => ByteArray.mk #[6, 14, 60, 61, 15]
  | 23 => ByteArray.mk #[7, 15, 62, 63, 16]
  | 24 => ByteArray.mk #[8, 16, 64, 65, 17]
  | 25 => ByteArray.mk #[9, 17, 66, 67, 18]
  | 26 => ByteArray.mk #[10, 18, 68, 69, 19]
  | 27 => ByteArray.mk #[11, 19, 70, 71, 12]
  | 28 => ByteArray.mk #[29, 30, 34, 43, 35, 31]
  | 29 => ByteArray.mk #[28, 31, 39, 40, 32, 30]
  | 30 => ByteArray.mk #[28, 29, 32, 33, 34]
  | 31 => ByteArray.mk #[28, 35, 36, 37, 38, 39, 29]
  | 32 => ByteArray.mk #[29, 40, 48, 41, 33, 30]
  | 33 => ByteArray.mk #[30, 32, 41, 49, 42, 34]
  | 34 => ByteArray.mk #[28, 30, 33, 42, 50, 43]
  | 35 => ByteArray.mk #[28, 43, 51, 44, 36, 31]
  | 36 => ByteArray.mk #[31, 35, 44, 52, 45, 37]
  | 37 => ByteArray.mk #[31, 36, 45, 53, 46, 38]
  | 38 => ByteArray.mk #[31, 37, 46, 54, 47, 39]
  | 39 => ByteArray.mk #[29, 31, 38, 47, 55, 40]
  | 40 => ByteArray.mk #[29, 39, 55, 56, 71, 48, 32]
  | 41 => ByteArray.mk #[32, 48, 70, 69, 49, 33]
  | 42 => ByteArray.mk #[33, 49, 68, 67, 50, 34]
  | 43 => ByteArray.mk #[28, 34, 50, 66, 65, 51, 35]
  | 44 => ByteArray.mk #[35, 51, 64, 63, 52, 36]
  | 45 => ByteArray.mk #[36, 52, 62, 61, 53, 37]
  | 46 => ByteArray.mk #[37, 53, 60, 59, 54, 38]
  | 47 => ByteArray.mk #[38, 54, 58, 57, 55, 39]
  | 48 => ByteArray.mk #[32, 40, 71, 70, 41]
  | 49 => ByteArray.mk #[33, 41, 69, 68, 42]
  | 50 => ByteArray.mk #[34, 42, 67, 66, 43]
  | 51 => ByteArray.mk #[35, 43, 65, 64, 44]
  | 52 => ByteArray.mk #[36, 44, 63, 62, 45]
  | 53 => ByteArray.mk #[37, 45, 61, 60, 46]
  | 54 => ByteArray.mk #[38, 46, 59, 58, 47]
  | 55 => ByteArray.mk #[39, 47, 57, 56, 40]
  | 56 => ByteArray.mk #[12, 71, 40, 55, 57, 20]
  | 57 => ByteArray.mk #[13, 20, 56, 55, 47, 58]
  | 58 => ByteArray.mk #[13, 57, 47, 54, 59, 21]
  | 59 => ByteArray.mk #[14, 21, 58, 54, 46, 60]
  | 60 => ByteArray.mk #[14, 59, 46, 53, 61, 22]
  | 61 => ByteArray.mk #[15, 22, 60, 53, 45, 62]
  | 62 => ByteArray.mk #[15, 61, 45, 52, 63, 23]
  | 63 => ByteArray.mk #[16, 23, 62, 52, 44, 64]
  | 64 => ByteArray.mk #[16, 63, 44, 51, 65, 24]
  | 65 => ByteArray.mk #[17, 24, 64, 51, 43, 66]
  | 66 => ByteArray.mk #[17, 65, 43, 50, 67, 25]
  | 67 => ByteArray.mk #[18, 25, 66, 50, 42, 68]
  | 68 => ByteArray.mk #[18, 67, 42, 49, 69, 26]
  | 69 => ByteArray.mk #[19, 26, 68, 49, 41, 70]
  | 70 => ByteArray.mk #[19, 69, 41, 48, 71, 27]
  | 71 => ByteArray.mk #[12, 27, 70, 48, 40, 56]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 72,by omega⟩

theorem byte_bounds : ∀ v : V, (encodedRow v).data.toList.all
    (fun b => decide (b.toNat < 72)) = true := by decide +kernel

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
    0, 0, 0, 0, 1, 2, 0, 0, 3, 3, 3, 1,
    1, 4, 6, 0, 7, 8, 9, 11, 4, 5, 6, 7,
    8, 9, 10, 11, 29, 40, 29, 36, 40, 41, 43, 44,
    45, 45, 46, 40, 56, 69, 67, 65, 63, 61, 59, 57,
    71, 69, 66, 64, 62, 61, 59, 56, 12, 13, 13, 14,
    14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 12
  ]
def rank : V → ℕ := ![
    0, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2,
    2, 3, 2, 1, 2, 3, 3, 3, 3, 3, 2, 2,
    3, 3, 3, 3, 6, 5, 6, 5, 5, 6, 6, 5,
    4, 4, 5, 5, 4, 5, 5, 5, 4, 3, 4, 5,
    4, 5, 5, 4, 3, 3, 4, 4, 3, 4, 4, 3,
    3, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 3
  ]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v := by
  decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 420 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

abbrev Index := ThetaWheelListRepair.Vertex 2 4

def petal : Index → V
  | .inl false => 0
  | .inl true => 1
  | .inr (.inl i) => ![6, 5, 4] i
  | .inr (.inr i) => ![7, 8, 9, 10, 11] i

def embedding : ThetaWheelListRepair.graph 2 4 ↪g graph where
  toFun := petal
  inj' := by decide +kernel
  map_rel_iff' := by decide +kernel

def cluster : Set V := {v | v.val < 20}
instance : DecidablePred (· ∈ cluster) := fun v => inferInstanceAs (Decidable (v.val < 20))
instance : DecidablePred (· ∈ Set.range embedding) := by
  intro v
  change Decidable (∃ i : Index, embedding i = v)
  infer_instance

def clusterParent : V → V := ![
    0, 0, 0, 0, 1, 2, 0, 0, 3, 3, 3, 1,
    1, 4, 6, 0, 7, 8, 9, 11, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
def clusterRank : V → ℕ := ![
    0, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2,
    2, 3, 2, 1, 2, 3, 3, 3, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]

theorem cluster_parents : ∀ v : V, v ∈ cluster → clusterParent v ∈ cluster ∧
    (v ≠ 0 → graph.Adj v (clusterParent v) ∧ clusterRank (clusterParent v) < clusterRank v) := by
  decide +kernel

theorem cluster_connected : (graph.induce cluster).Connected := by
  let root : cluster := ⟨0,by decide +kernel⟩
  let parent' (v : cluster) : cluster := ⟨clusterParent v.val,(cluster_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => clusterRank v.val)
  intro v different
  exact (cluster_parents v.val v.property).2 (fun same => different (Subtype.ext same))

def upperFree : Fin (2 + 1) → V := ![22, 21, 20]
def lowerFree : Fin (4 + 1) → V := ![23, 24, 25, 26, 27]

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
    22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22,
    22, 22, 22, 22, 22, 22, 22, 22, 57, 59, 22, 62,
    64, 66, 68, 71, 31, 31, 28, 37, 29, 30, 28, 36,
    45, 46, 46, 38, 39, 32, 34, 35, 36, 61, 60, 38,
    40, 33, 43, 35, 45, 60, 46, 39, 57, 58, 59, 60,
    22, 22, 61, 62, 63, 64, 43, 50, 42, 41, 48, 40
  ]
def exteriorRank : V → ℕ := ![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 0, 3,
    5, 7, 9, 7, 5, 5, 6, 4, 6, 7, 6, 4,
    3, 3, 3, 4, 5, 7, 7, 5, 4, 2, 2, 4,
    6, 8, 6, 5, 3, 2, 3, 5, 5, 4, 3, 2,
    1, 1, 2, 3, 4, 5, 6, 7, 8, 8, 7, 6
  ]

theorem exterior_parents : ∀ v : V, v ∉ cluster → exteriorParent v ∉ cluster ∧
    (v ≠ 22 → graph.Adj v (exteriorParent v) ∧
      exteriorRank (exteriorParent v) < exteriorRank v) := by decide +kernel

theorem exterior_connected : (graph.induce clusterᶜ).Connected := by
  let root : {v : V // v ∉ cluster} := ⟨22,by decide +kernel⟩
  let parent' (v : {v : V // v ∉ cluster}) : {v : V // v ∉ cluster} := ⟨exteriorParent v.val,
    (exterior_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => exteriorRank v.val)
  intro v different
  exact (exterior_parents v.val v.property).2 (fun same => different (Subtype.ext same))

def baseColour : V → Color := ![
    Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0,
    Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0,
    Color.c0, Color.c0, Color.c0, Color.c0, Color.c3, Color.c2, Color.c3, Color.c3,
    Color.c3, Color.c3, Color.c2, Color.c3, Color.c1, Color.c2, Color.c0, Color.c0,
    Color.c1, Color.c3, Color.c2, Color.c2, Color.c1, Color.c2, Color.c3, Color.c1,
    Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0,
    Color.c3, Color.c2, Color.c3, Color.c3, Color.c3, Color.c3, Color.c2, Color.c3,
    Color.c1, Color.c2, Color.c1, Color.c3, Color.c1, Color.c2, Color.c1, Color.c2,
    Color.c1, Color.c2, Color.c1, Color.c2, Color.c1, Color.c3, Color.c1, Color.c2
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

theorem degree_domain : ∀ v : V, graph.degree v = 5 ∨ graph.degree v = 6 ∨ graph.degree v = 7 := by
  simp_rw [degree_length]
  decide +kernel

/-- Each possible degree-six hub either sees a degree-seven vertex or
has an isolated degree-five neighbour. Neither is a matched-wheel profile. -/
theorem no_matched_profile : ∀ v : V, graph.degree v = 6 →
    (∃ w : V, graph.Adj v w ∧ graph.degree w = 7) ∨
    (∃ w : V, graph.Adj v w ∧ graph.degree w = 5 ∧
      ∀ x : V, graph.Adj v x → graph.degree x = 5 → ¬ graph.Adj w x) := by
  simp_rw [degree_length]
  decide +kernel

theorem short_triangles : FiniteWheelGeometry.triangles star := by
  unfold FiniteWheelGeometry.triangles
  intro a
  fin_cases a <;> decide +kernel

theorem short_fours : FiniteWheelGeometry.fours star := by
  unfold FiniteWheelGeometry.fours
  intro a
  fin_cases a <;> decide +kernel

theorem short_fives : FiniteWheelGeometry.fives star := by
  unfold FiniteWheelGeometry.fives
  intro a
  fin_cases a <;> decide +kernel

theorem geometric_domain : WheelGeometricDomain.Data rotation := by
  exact {
    cyclic := cyclic
    triangular := triangular
    triangle_facial := fun _ _ _ =>
      FiniteWheelGeometry.triangle_facial star symmetric loopless steps outer short_triangles
    four_cycle_chord := fun _ _ _ _ =>
      FiniteWheelGeometry.four_cycle_chord star symmetric loopless short_fours
    five_filling := FiniteWheelGeometry.five_filling star symmetric loopless nodup short_fives
    minimum_degree := by
      intro v
      change 5 ≤ graph.degree v
      rw [degree_length]
      fin_cases v <;> decide +kernel
  }

end
end FourColor.ThetaWheelFiveSevenExample
