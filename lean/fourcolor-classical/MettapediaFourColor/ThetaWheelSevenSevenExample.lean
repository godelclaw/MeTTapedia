import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.FiniteWheelGeometry
import MettapediaFourColor.ThetaWheelCarrierRepair

/-!
# A coupled 7/7 odd-wheel spherical consumer

Complete cyclic stars describe a spherical graph containing two touching
odd-wheel rims. The geometric occurrence, connected cluster and exterior
are checked independently of colouring. The general theta theorem then
reconstructs from every complete colouring of its planar smaller carrier.
-/

namespace FourColor.ThetaWheelSevenSevenExample

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

set_option maxRecDepth 65536
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

noncomputable section

abbrev V := Fin 88

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[1, 2, 8, 19, 9, 3]
  | 1 => ByteArray.mk #[0, 3, 13, 14, 4, 2]
  | 2 => ByteArray.mk #[0, 1, 4, 5, 6, 7, 8]
  | 3 => ByteArray.mk #[0, 9, 10, 11, 12, 13, 1]
  | 4 => ByteArray.mk #[1, 14, 24, 15, 5, 2]
  | 5 => ByteArray.mk #[2, 4, 15, 25, 16, 6]
  | 6 => ByteArray.mk #[2, 5, 16, 26, 17, 7]
  | 7 => ByteArray.mk #[2, 6, 17, 27, 18, 8]
  | 8 => ByteArray.mk #[0, 2, 7, 18, 28, 19]
  | 9 => ByteArray.mk #[0, 19, 29, 20, 10, 3]
  | 10 => ByteArray.mk #[3, 9, 20, 30, 21, 11]
  | 11 => ByteArray.mk #[3, 10, 21, 31, 22, 12]
  | 12 => ByteArray.mk #[3, 11, 22, 32, 23, 13]
  | 13 => ByteArray.mk #[1, 3, 12, 23, 33, 14]
  | 14 => ByteArray.mk #[1, 13, 33, 87, 68, 24, 4]
  | 15 => ByteArray.mk #[4, 24, 69, 70, 25, 5]
  | 16 => ByteArray.mk #[5, 25, 71, 72, 26, 6]
  | 17 => ByteArray.mk #[6, 26, 73, 74, 27, 7]
  | 18 => ByteArray.mk #[7, 27, 75, 76, 28, 8]
  | 19 => ByteArray.mk #[0, 8, 28, 77, 78, 29, 9]
  | 20 => ByteArray.mk #[9, 29, 79, 80, 30, 10]
  | 21 => ByteArray.mk #[10, 30, 81, 82, 31, 11]
  | 22 => ByteArray.mk #[11, 31, 83, 84, 32, 12]
  | 23 => ByteArray.mk #[12, 32, 85, 86, 33, 13]
  | 24 => ByteArray.mk #[4, 14, 68, 69, 15]
  | 25 => ByteArray.mk #[5, 15, 70, 71, 16]
  | 26 => ByteArray.mk #[6, 16, 72, 73, 17]
  | 27 => ByteArray.mk #[7, 17, 74, 75, 18]
  | 28 => ByteArray.mk #[8, 18, 76, 77, 19]
  | 29 => ByteArray.mk #[9, 19, 78, 79, 20]
  | 30 => ByteArray.mk #[10, 20, 80, 81, 21]
  | 31 => ByteArray.mk #[11, 21, 82, 83, 22]
  | 32 => ByteArray.mk #[12, 22, 84, 85, 23]
  | 33 => ByteArray.mk #[13, 23, 86, 87, 14]
  | 34 => ByteArray.mk #[35, 36, 42, 53, 43, 37]
  | 35 => ByteArray.mk #[34, 37, 47, 48, 38, 36]
  | 36 => ByteArray.mk #[34, 35, 38, 39, 40, 41, 42]
  | 37 => ByteArray.mk #[34, 43, 44, 45, 46, 47, 35]
  | 38 => ByteArray.mk #[35, 48, 58, 49, 39, 36]
  | 39 => ByteArray.mk #[36, 38, 49, 59, 50, 40]
  | 40 => ByteArray.mk #[36, 39, 50, 60, 51, 41]
  | 41 => ByteArray.mk #[36, 40, 51, 61, 52, 42]
  | 42 => ByteArray.mk #[34, 36, 41, 52, 62, 53]
  | 43 => ByteArray.mk #[34, 53, 63, 54, 44, 37]
  | 44 => ByteArray.mk #[37, 43, 54, 64, 55, 45]
  | 45 => ByteArray.mk #[37, 44, 55, 65, 56, 46]
  | 46 => ByteArray.mk #[37, 45, 56, 66, 57, 47]
  | 47 => ByteArray.mk #[35, 37, 46, 57, 67, 48]
  | 48 => ByteArray.mk #[35, 47, 67, 68, 87, 58, 38]
  | 49 => ByteArray.mk #[38, 58, 86, 85, 59, 39]
  | 50 => ByteArray.mk #[39, 59, 84, 83, 60, 40]
  | 51 => ByteArray.mk #[40, 60, 82, 81, 61, 41]
  | 52 => ByteArray.mk #[41, 61, 80, 79, 62, 42]
  | 53 => ByteArray.mk #[34, 42, 62, 78, 77, 63, 43]
  | 54 => ByteArray.mk #[43, 63, 76, 75, 64, 44]
  | 55 => ByteArray.mk #[44, 64, 74, 73, 65, 45]
  | 56 => ByteArray.mk #[45, 65, 72, 71, 66, 46]
  | 57 => ByteArray.mk #[46, 66, 70, 69, 67, 47]
  | 58 => ByteArray.mk #[38, 48, 87, 86, 49]
  | 59 => ByteArray.mk #[39, 49, 85, 84, 50]
  | 60 => ByteArray.mk #[40, 50, 83, 82, 51]
  | 61 => ByteArray.mk #[41, 51, 81, 80, 52]
  | 62 => ByteArray.mk #[42, 52, 79, 78, 53]
  | 63 => ByteArray.mk #[43, 53, 77, 76, 54]
  | 64 => ByteArray.mk #[44, 54, 75, 74, 55]
  | 65 => ByteArray.mk #[45, 55, 73, 72, 56]
  | 66 => ByteArray.mk #[46, 56, 71, 70, 57]
  | 67 => ByteArray.mk #[47, 57, 69, 68, 48]
  | 68 => ByteArray.mk #[14, 87, 48, 67, 69, 24]
  | 69 => ByteArray.mk #[15, 24, 68, 67, 57, 70]
  | 70 => ByteArray.mk #[15, 69, 57, 66, 71, 25]
  | 71 => ByteArray.mk #[16, 25, 70, 66, 56, 72]
  | 72 => ByteArray.mk #[16, 71, 56, 65, 73, 26]
  | 73 => ByteArray.mk #[17, 26, 72, 65, 55, 74]
  | 74 => ByteArray.mk #[17, 73, 55, 64, 75, 27]
  | 75 => ByteArray.mk #[18, 27, 74, 64, 54, 76]
  | 76 => ByteArray.mk #[18, 75, 54, 63, 77, 28]
  | 77 => ByteArray.mk #[19, 28, 76, 63, 53, 78]
  | 78 => ByteArray.mk #[19, 77, 53, 62, 79, 29]
  | 79 => ByteArray.mk #[20, 29, 78, 62, 52, 80]
  | 80 => ByteArray.mk #[20, 79, 52, 61, 81, 30]
  | 81 => ByteArray.mk #[21, 30, 80, 61, 51, 82]
  | 82 => ByteArray.mk #[21, 81, 51, 60, 83, 31]
  | 83 => ByteArray.mk #[22, 31, 82, 60, 50, 84]
  | 84 => ByteArray.mk #[22, 83, 50, 59, 85, 32]
  | 85 => ByteArray.mk #[23, 32, 84, 59, 49, 86]
  | 86 => ByteArray.mk #[23, 85, 49, 58, 87, 33]
  | 87 => ByteArray.mk #[14, 33, 86, 58, 48, 68]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 88,by omega⟩

theorem byte_bounds : ∀ v : V, (encodedRow v).data.toList.all
    (fun b => decide (b.toNat < 88)) = true := by decide +kernel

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
    0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 3, 3,
    3, 1, 1, 4, 5, 6, 8, 0, 9, 10, 11, 13,
    4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 53, 48,
    34, 34, 48, 49, 51, 52, 53, 53, 54, 56, 57, 48,
    68, 85, 83, 81, 79, 77, 75, 73, 71, 69, 87, 85,
    82, 80, 78, 77, 75, 72, 70, 68, 14, 15, 15, 16,
    16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22,
    22, 23, 23, 14
  ]
def rank : V → ℕ := ![
    0, 1, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2,
    2, 2, 2, 3, 3, 3, 2, 1, 2, 3, 3, 3,
    3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 4, 5,
    5, 5, 5, 6, 6, 5, 4, 4, 5, 6, 6, 5,
    4, 5, 5, 5, 4, 3, 4, 5, 5, 5, 4, 5,
    5, 4, 3, 3, 4, 5, 5, 4, 3, 4, 4, 4,
    4, 4, 4, 3, 3, 2, 2, 3, 3, 4, 4, 4,
    4, 4, 4, 3
  ]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v := by
  decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 516 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

abbrev Index := ThetaWheelListRepair.Vertex 4 4

def petal : Index → V
  | .inl false => 0
  | .inl true => 1
  | .inr (.inl i) => ![8, 7, 6, 5, 4] i
  | .inr (.inr i) => ![9, 10, 11, 12, 13] i

def embedding : ThetaWheelListRepair.graph 4 4 ↪g graph where
  toFun := petal
  inj' := by decide +kernel
  map_rel_iff' := by decide +kernel

def cluster : Set V := {v | v.val < 24}
instance : DecidablePred (· ∈ cluster) := fun v => inferInstanceAs (Decidable (v.val < 24))
instance : DecidablePred (· ∈ Set.range embedding) := by
  intro v
  change Decidable (∃ i : Index, embedding i = v)
  infer_instance

def clusterParent : V → V := ![
    0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 3, 3,
    3, 1, 1, 4, 5, 6, 8, 0, 9, 10, 11, 13,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0
  ]
def clusterRank : V → ℕ := ![
    0, 1, 1, 1, 2, 2, 2, 2, 1, 1, 2, 2,
    2, 2, 2, 3, 3, 3, 2, 1, 2, 3, 3, 3,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0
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

def upperFree : Fin (4 + 1) → V := ![28, 27, 26, 25, 24]
def lowerFree : Fin (4 + 1) → V := ![29, 30, 31, 32, 33]

def occurrence : ThetaWheelOccurrence.Data graph where
  p := 4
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
    28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28,
    28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28,
    68, 71, 73, 75, 28, 78, 80, 82, 85, 87, 53, 34,
    34, 43, 35, 36, 36, 42, 53, 54, 54, 44, 37, 37,
    35, 38, 39, 41, 42, 77, 76, 44, 45, 46, 38, 39,
    40, 41, 53, 76, 54, 45, 46, 47, 48, 57, 57, 56,
    73, 74, 75, 76, 28, 28, 77, 78, 79, 80, 51, 50,
    50, 49, 49, 48
  ]
def exteriorRank : V → ℕ := ![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    7, 7, 5, 3, 0, 3, 5, 7, 8, 7, 3, 4,
    4, 4, 5, 5, 5, 4, 3, 3, 3, 4, 5, 5,
    5, 6, 6, 5, 4, 2, 2, 4, 5, 6, 6, 6,
    6, 5, 3, 2, 3, 5, 6, 6, 6, 7, 7, 6,
    5, 4, 3, 2, 1, 1, 2, 3, 4, 5, 6, 7,
    7, 7, 7, 6
  ]

theorem exterior_parents : ∀ v : V, v ∉ cluster → exteriorParent v ∉ cluster ∧
    (v ≠ 28 → graph.Adj v (exteriorParent v) ∧
      exteriorRank (exteriorParent v) < exteriorRank v) := by decide +kernel

theorem exterior_connected : (graph.induce clusterᶜ).Connected := by
  let root : {v : V // v ∉ cluster} := ⟨28,by decide +kernel⟩
  let parent' (v : {v : V // v ∉ cluster}) : {v : V // v ∉ cluster} := ⟨exteriorParent v.val,
    (exterior_parents v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => exteriorRank v.val)
  intro v different
  exact (exterior_parents v.val v.property).2 (fun same => different (Subtype.ext same))

def baseColour : V → Color := ![
    Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0,
    Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0,
    Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0,
    Color.c3, Color.c2, Color.c3, Color.c3, Color.c3, Color.c2, Color.c3, Color.c3,
    Color.c3, Color.c3, Color.c1, Color.c2, Color.c0, Color.c0, Color.c1, Color.c2,
    Color.c1, Color.c2, Color.c3, Color.c2, Color.c1, Color.c2, Color.c3, Color.c1,
    Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0, Color.c0,
    Color.c0, Color.c0, Color.c3, Color.c3, Color.c3, Color.c3, Color.c2, Color.c3,
    Color.c3, Color.c3, Color.c2, Color.c3, Color.c1, Color.c2, Color.c1, Color.c3,
    Color.c1, Color.c2, Color.c1, Color.c2, Color.c1, Color.c2, Color.c1, Color.c3,
    Color.c1, Color.c2, Color.c1, Color.c2, Color.c1, Color.c2, Color.c1, Color.c2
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
end FourColor.ThetaWheelSevenSevenExample
