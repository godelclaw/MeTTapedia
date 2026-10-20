import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.NearLinearDiamondData
import MettapediaFourColor.JointWheelCarrierRepair
import MettapediaFourColor.JointWheelPacking
import MettapediaFourColor.JointWheelLevelSeparation

/-!
# Two simultaneous six-wheels with pentagon pairs

Two actual wheel disks are joined by a triangulated annulus. Complete
cyclic stars, connected open boundaries and a complete joint quotient
colouring are checked below. The general simultaneous operation provides
planarity and reconstruction; no complete Four Colour theorem is used.
-/

namespace FourColor.JointWheelPairedExample

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

noncomputable section

abbrev V := Fin 44

def rowSource (v : V) : String :=
  match v.val with
  | 0 => "1 11 16 9 43 34\n"
  | 1 => "0 34 35 2 12 11\n"
  | 2 => "1 35 36 3 13 12\n"
  | 3 => "2 36 37 4 13\n"
  | 4 => "3 37 38 5 14 13\n"
  | 5 => "4 38 39 6 14\n"
  | 6 => "5 39 40 7 15 14\n"
  | 7 => "6 40 41 8 15\n"
  | 8 => "7 41 42 9 16 15\n"
  | 9 => "0 16 8 42 43\n"
  | 10 => "11 12 13 14 15 16\n"
  | 11 => "0 1 12 10 16\n"
  | 12 => "1 2 13 10 11\n"
  | 13 => "2 3 4 14 10 12\n"
  | 14 => "4 5 6 15 10 13\n"
  | 15 => "6 7 8 16 10 14\n"
  | 16 => "0 11 10 15 8 9\n"
  | 17 => "18 28 33 26 34 43\n"
  | 18 => "17 43 42 19 29 28\n"
  | 19 => "18 42 41 20 30 29\n"
  | 20 => "19 41 40 21 30\n"
  | 21 => "20 40 39 22 31 30\n"
  | 22 => "21 39 38 23 31\n"
  | 23 => "22 38 37 24 32 31\n"
  | 24 => "23 37 36 25 32\n"
  | 25 => "24 36 35 26 33 32\n"
  | 26 => "17 33 25 35 34\n"
  | 27 => "28 29 30 31 32 33\n"
  | 28 => "17 18 29 27 33\n"
  | 29 => "18 19 30 27 28\n"
  | 30 => "19 20 21 31 27 29\n"
  | 31 => "21 22 23 32 27 30\n"
  | 32 => "23 24 25 33 27 31\n"
  | 33 => "17 28 27 32 25 26\n"
  | 34 => "0 43 17 26 35 1\n"
  | 35 => "1 34 26 25 36 2\n"
  | 36 => "2 35 25 24 37 3\n"
  | 37 => "3 36 24 23 38 4\n"
  | 38 => "4 37 23 22 39 5\n"
  | 39 => "5 38 22 21 40 6\n"
  | 40 => "6 39 21 20 41 7\n"
  | 41 => "7 40 20 19 42 8\n"
  | 42 => "8 41 19 18 43 9\n"
  | 43 => "0 9 42 18 17 34\n"
  | _ => ""

def rawRow (v : V) : List ℕ := (NearLinearDiamondData.rows (rowSource v)).headD []

theorem row_valid : ∀ v : V, (rawRow v).all (fun n => decide (n < 44)) = true := by
  decide +kernel

/-- Flat adjacency bytes per row; the textual decoding is
checked once, then all incidence proofs use the same decoded neighbours. -/
def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[1, 11, 16, 9, 43, 34]
  | 1 => ByteArray.mk #[0, 34, 35, 2, 12, 11]
  | 2 => ByteArray.mk #[1, 35, 36, 3, 13, 12]
  | 3 => ByteArray.mk #[2, 36, 37, 4, 13]
  | 4 => ByteArray.mk #[3, 37, 38, 5, 14, 13]
  | 5 => ByteArray.mk #[4, 38, 39, 6, 14]
  | 6 => ByteArray.mk #[5, 39, 40, 7, 15, 14]
  | 7 => ByteArray.mk #[6, 40, 41, 8, 15]
  | 8 => ByteArray.mk #[7, 41, 42, 9, 16, 15]
  | 9 => ByteArray.mk #[0, 16, 8, 42, 43]
  | 10 => ByteArray.mk #[11, 12, 13, 14, 15, 16]
  | 11 => ByteArray.mk #[0, 1, 12, 10, 16]
  | 12 => ByteArray.mk #[1, 2, 13, 10, 11]
  | 13 => ByteArray.mk #[2, 3, 4, 14, 10, 12]
  | 14 => ByteArray.mk #[4, 5, 6, 15, 10, 13]
  | 15 => ByteArray.mk #[6, 7, 8, 16, 10, 14]
  | 16 => ByteArray.mk #[0, 11, 10, 15, 8, 9]
  | 17 => ByteArray.mk #[18, 28, 33, 26, 34, 43]
  | 18 => ByteArray.mk #[17, 43, 42, 19, 29, 28]
  | 19 => ByteArray.mk #[18, 42, 41, 20, 30, 29]
  | 20 => ByteArray.mk #[19, 41, 40, 21, 30]
  | 21 => ByteArray.mk #[20, 40, 39, 22, 31, 30]
  | 22 => ByteArray.mk #[21, 39, 38, 23, 31]
  | 23 => ByteArray.mk #[22, 38, 37, 24, 32, 31]
  | 24 => ByteArray.mk #[23, 37, 36, 25, 32]
  | 25 => ByteArray.mk #[24, 36, 35, 26, 33, 32]
  | 26 => ByteArray.mk #[17, 33, 25, 35, 34]
  | 27 => ByteArray.mk #[28, 29, 30, 31, 32, 33]
  | 28 => ByteArray.mk #[17, 18, 29, 27, 33]
  | 29 => ByteArray.mk #[18, 19, 30, 27, 28]
  | 30 => ByteArray.mk #[19, 20, 21, 31, 27, 29]
  | 31 => ByteArray.mk #[21, 22, 23, 32, 27, 30]
  | 32 => ByteArray.mk #[23, 24, 25, 33, 27, 31]
  | 33 => ByteArray.mk #[17, 28, 27, 32, 25, 26]
  | 34 => ByteArray.mk #[0, 43, 17, 26, 35, 1]
  | 35 => ByteArray.mk #[1, 34, 26, 25, 36, 2]
  | 36 => ByteArray.mk #[2, 35, 25, 24, 37, 3]
  | 37 => ByteArray.mk #[3, 36, 24, 23, 38, 4]
  | 38 => ByteArray.mk #[4, 37, 23, 22, 39, 5]
  | 39 => ByteArray.mk #[5, 38, 22, 21, 40, 6]
  | 40 => ByteArray.mk #[6, 39, 21, 20, 41, 7]
  | 41 => ByteArray.mk #[7, 40, 20, 19, 42, 8]
  | 42 => ByteArray.mk #[8, 41, 19, 18, 43, 9]
  | 43 => ByteArray.mk #[0, 9, 42, 18, 17, 34]
  | _ => ByteArray.empty

def decodedRow (v : V) : List ℕ :=
  (encodedRow v).data.toList.map UInt8.toNat

theorem decoded_row (v : V) : decodedRow v = rawRow v := by
  fin_cases v <;> decide +kernel

def star (v : V) : List V := (decodedRow v).map fun n => ⟨n % 44, by omega⟩

theorem symmetric : ∀ u v : V, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : V, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : V, (star v).Nodup := by decide +kernel

def graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(0, 1), by decide +kernel⟩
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
    0, 0, 1, 2, 3, 14, 15, 8, 9, 0, 11, 0,
    1, 2, 10, 16, 0, 34, 43, 42, 41, 40, 39, 37,
    36, 35, 34, 28, 17, 18, 19, 32, 25, 17, 0, 1,
    2, 3, 4, 6, 7, 8, 9, 0
  ]
def rank : V → ℕ := ![
    0, 1, 2, 3, 4, 4, 3, 3, 2, 1, 2, 1,
    2, 3, 3, 2, 1, 2, 2, 3, 4, 5, 5, 5,
    4, 3, 2, 4, 3, 3, 4, 5, 4, 3, 1, 2,
    3, 4, 5, 4, 4, 3, 2, 1
  ]
def level : V → ℕ := ![
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1,
    1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4,
    4, 4, 4, 6, 5, 5, 5, 5, 5, 5, 3, 3,
    3, 3, 3, 3, 3, 3, 3, 3
  ]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v := by
  decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 252 := by
  have count : Fintype.card graph.Dart = ∑ v : V, graph.degree v := by
    exact graph.dart_card_eq_sum_degrees
  calc
    _ = ∑ v : V, graph.degree v := count
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

def hub (i : Fin 2) : V := ![10, 27] i
def petals (i : Fin 2) : Fin 6 → V := ![
  ![11, 12, 13, 14, 15, 16],
  ![28, 29, 30, 31, 32, 33]] i
def hatRow (i : Fin 2) : List V := ![[0, 2, 4, 6, 8], [17, 19, 21, 23, 25]] i
def hats (i : Fin 2) : Set V := {v | v ∈ hatRow i}
instance (i : Fin 2) : DecidablePred (· ∈ hats i) := fun _ => inferInstanceAs (Decidable (_ ∈ hatRow i))
def free (i : Fin 2) : Fin 6 → V := ![
  ![1, 1, 3, 5, 7, 9],
  ![18, 18, 20, 22, 24, 26]] i

def occurrence (i : Fin 2) : MatchedWheelOccurrence.Data graph where
  n := 4
  even := by decide
  hub := hub i
  petal := petals i
  petal_injective := by fin_cases i <;> decide +kernel
  hub_ne_petal := by fin_cases i <;> decide +kernel
  hub_adj := by fin_cases i <;> decide +kernel
  rim_adj := by fin_cases i <;> decide +kernel
  hats := hats i
  hat_ne_hub := by fin_cases i <;> decide +kernel
  hat_ne_petal := by fin_cases i <;> decide +kernel
  independent := by fin_cases i <;> decide +kernel
  incident := by fin_cases i <;> decide +kernel
  free := free i
  free_ne_hub := by fin_cases i <;> decide +kernel
  free_ne_petal := by fin_cases i <;> decide +kernel
  free_not_hat := by fin_cases i <;> decide +kernel
  free_adj := by fin_cases i <;> decide +kernel
  attachments := by fin_cases i <;> decide +kernel

instance clusterDecidable (i : Fin 2) : DecidablePred (· ∈ (occurrence i).cluster) := by
  intro v
  change Decidable ((v = hub i ∨ ∃ j : Fin 6, v = petals i j) ∨ v ∈ hats i)
  infer_instance

instance boundaryDecidable (i : Fin 2) :
    DecidablePred (· ∈ JointWheelExterior.boundary occurrence i) := by
  intro v
  change Decidable (v ∉ (occurrence i).cluster ∧
    ∃ u : V, u ∈ (occurrence i).cluster ∧ graph.Adj u v)
  infer_instance

theorem hub_order : ∀ (i : Fin 2) (j : Fin 6),
    (rotation.vertexRotation
      (⟨(hub i, petals i j), ((occurrence i).hub_adj _).mpr ⟨j, rfl⟩⟩ : graph.Dart)).snd =
        petals i (j + 1) := by decide +kernel

theorem hub_degrees (i : Fin 2) : graph.degree (hub i) = 6 := by
  rw [degree_length]
  fin_cases i <;> decide +kernel

theorem matched_degrees : ∀ i : Fin 2, ∃ j : Fin 6, graph.degree (petals i j) = 5 ∧
    graph.degree (petals i (j + 1)) = 5 ∧ free i j = free i (j + 1) ∧
    ∀ k : Fin 6, k ≠ j → k ≠ j + 1 → graph.degree (petals i k) = 6 := by
  simp_rw [degree_length]
  decide +kernel

theorem level_step : ∀ u v : V, graph.Adj u v → level v ≤ level u + 1 := by decide +kernel
theorem hub_levels : level (hub 0) = 0 ∧ level (hub 1) = 6 := by decide +kernel

theorem separated_guards : JointWheelQuotient.Separated occurrence ∧
    JointWheelExterior.NoCross occurrence :=
  JointWheelLevelSeparation.separated_guards occurrence level level_step (by decide +kernel)

def boundaryParent (i : Fin 2) : V → V := ![
  ![
    1, 1, 1, 36, 1, 38, 1, 41, 1, 43, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    35, 36, 37, 38, 41, 42, 43, 34
  ],
  ![
    18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18,
    18, 18, 18, 18, 18, 18, 18, 18, 41, 18, 39, 18,
    36, 18, 34, 18, 18, 18, 18, 18, 18, 18, 43, 34,
    35, 36, 39, 40, 41, 42, 18, 18
  ]] i
def boundaryRank (i : Fin 2) : V → ℕ := ![
  ![
    0, 0, 0, 3, 0, 5, 0, 5, 0, 3, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
    2, 3, 4, 5, 5, 4, 3, 2
  ],
  ![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 5, 0,
    5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 2, 3,
    4, 5, 5, 4, 3, 2, 1, 1
  ]] i

theorem boundary_parents : ∀ (i : Fin 2) (v : V),
    v ∈ JointWheelExterior.boundary occurrence i →
      boundaryParent i v ∈ JointWheelExterior.boundary occurrence i ∧
        (v ≠ free i 0 → graph.Adj v (boundaryParent i v) ∧
          boundaryRank i (boundaryParent i v) < boundaryRank i v) := by decide +kernel

def boundaryRoot (i : Fin 2) : JointWheelExterior.boundary occurrence i :=
  ⟨free i 0, (occurrence i).free_not_cluster 0,
    petals i 0, (occurrence i).petal_mem_cluster 0, (occurrence i).free_adj 0⟩

theorem boundaries (i : Fin 2) :
    (graph.induce (JointWheelExterior.boundary occurrence i)).Connected := by
  let parent' (v : JointWheelExterior.boundary occurrence i) :=
    (⟨boundaryParent i v.val, (boundary_parents i v.val v.property).1⟩ :
      JointWheelExterior.boundary occurrence i)
  apply RankedGraphConnectivity.connected _ (boundaryRoot i) parent' (fun v => boundaryRank i v.val)
  intro v different
  exact (boundary_parents i v.val v.property).2
    (fun same => different (Subtype.ext same))

def baseColour : V → Color := ![
    .c0, .c3, .c0, .c3, .c0, .c3, .c0, .c3, .c0, .c3, .c0, .c0,
    .c0, .c0, .c0, .c0, .c0, .c0, .c3, .c0, .c3, .c0, .c3, .c0,
    .c3, .c0, .c3, .c0, .c0, .c0, .c0, .c0, .c0, .c0, .c1, .c2,
    .c1, .c2, .c1, .c2, .c1, .c2, .c1, .c2
  ]

theorem colour_constant : ∀ (i : Fin 2) (v : V), v ∈ (occurrence i).cluster →
    baseColour v = baseColour (hub i) := by decide +kernel

theorem coloured_edges : ∀ u v : V, graph.Adj u v → baseColour u ≠ baseColour v ∨
    ∃ i : Fin 2, u ∈ (occurrence i).cluster ∧ v ∈ (occurrence i).cluster := by decide +kernel

abbrev quotient := JointWheelQuotient.quotient occurrence separated_guards.1
abbrev carrier := QuotientDartGeometry.carrier rotation triangular quotient

noncomputable def colourValue : JointWheelQuotient.Vertex occurrence separated_guards.1 → Color :=
  Quotient.lift baseColour (by
    intro x y related
    rcases related with rfl | ⟨i, hx, hy⟩
    · rfl
    · exact (colour_constant i x hx).trans (colour_constant i y hy).symm)

noncomputable def colouring :
    (JointWheelQuotient.source occurrence separated_guards.1).Coloring Color :=
  SimpleGraph.Coloring.mk colourValue (by
    rintro a b ⟨different, x, y, edge, hx, hy⟩ same
    have equal : baseColour x = baseColour y := by
      change colourValue (quotient x) = colourValue (quotient y)
      change quotient x = a at hx
      change quotient y = b at hy
      rw [hx, hy]; exact same
    rcases coloured_edges x y edge with unequal | ⟨i, first, last⟩
    · exact unequal equal
    · exact different (hx.symm.trans
        (((JointWheelQuotient.quotient_eq occurrence separated_guards.1).mpr
          (Or.inr ⟨i, first, last⟩)).trans hy)))

noncomputable def dartColour
    (d : {d : graph.Dart // QuotientDartGeometry.keep quotient d}) : Color :=
  colouring (quotient d.val.fst)

theorem dart_colouring : carrier.GraphColoring dartColour := by
  constructor
  · intro d
    exact (colouring.valid (SimpleGraph.map_adj_apply' d.val.adj d.property)).symm
  · intro d
    exact congrArg colouring (QuotientDartGeometry.label_node rotation triangular quotient d)

theorem removed_darts : (∑ i : Fin 2, Nat.card (graph.induce (occurrence i).cluster).Dart) =
    88 := by
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

theorem cluster_vertices : (∑ i : Fin 2, Nat.card (occurrence i).cluster) = 24 := by
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

theorem quotient_vertices : Nat.card (JointWheelQuotient.Vertex occurrence separated_guards.1) =
    22 := by
  have partition := JointWheelRegionCounts.vertex_count occurrence separated_guards.1
  have original_count : Nat.card V = 44 := by simp only [V, Nat.card_fin]
  rw [cluster_vertices, original_count] at partition
  norm_num at partition
  omega

theorem retained_darts : Nat.card {d : graph.Dart // QuotientDartGeometry.keep quotient d} =
    164 := by
  have partition := JointWheelRegionCounts.dart_count occurrence separated_guards.1
  have original_count : Nat.card graph.Dart = 252 := by
    rw [Nat.card_eq_fintype_card]; exact darts
  rw [removed_darts, original_count] at partition
  change Nat.card {d : graph.Dart // QuotientDartGeometry.keep quotient d} + 88 =
    252 at partition
  omega

/-- This inhabited, colourable, two-piece spherical consumer uses the
one complete carrier witness for every reconstructed external port. -/
theorem actual_consumer : carrier.Planar ∧
    ∃ full : graph.Coloring Color,
      ∀ x, (∀ i j, x ≠ (occurrence i).petal j) → full x = colouring (quotient x) := by
  have geometry := JointWheelCarrierPlanar.planar_and_faithful rotation triangular sphere
    occurrence separated_guards.1 separated_guards.2 boundaries
  obtain ⟨C, full, observations, unchanged, _⟩ := JointWheelCarrierRepair.reconstruct
    rotation triangular sphere occurrence separated_guards.1 separated_guards.2 boundaries
      dartColour dart_colouring
  have same (w : JointWheelQuotient.Vertex occurrence separated_guards.1) : C w = colouring w := by
    obtain ⟨d, label⟩ := JointWheelCarrierPlanar.label_surjective rotation sphere
      occurrence separated_guards.1 w
    rw [← label]
    exact observations d
  exact ⟨geometry.1, full, fun x outside => (unchanged x outside).trans (same _)⟩

theorem strict_actual_darts : Nat.card {d : graph.Dart //
    QuotientDartGeometry.keep quotient d} < Nat.card graph.Dart :=
  JointWheelQuotient.strict_darts occurrence separated_guards.1 0

end
end FourColor.JointWheelPairedExample
