import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.NearLinearDiamondData
import MettapediaFourColor.JointWheelCarrierRepair
import MettapediaFourColor.JointWheelPacking
import MettapediaFourColor.JointWheelLevelSeparation

/-!
# Two simultaneous degree-eight matched wheels

Two actual wheel disks are joined by a triangulated annulus. Complete
cyclic stars, connected open boundaries and a complete joint quotient
colouring are checked below. The general simultaneous operation provides
planarity and reconstruction; no complete Four Colour theorem is used.
-/

namespace FourColor.JointWheelEightExample

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

noncomputable section

abbrev V := Fin 66

def rowSource (v : V) : String :=
  match v.val with
  | 0 => "1 17 24 15 65 50\n"
  | 1 => "0 50 51 2 17\n"
  | 2 => "1 51 52 3 18 17\n"
  | 3 => "2 52 53 4 18\n"
  | 4 => "3 53 54 5 19 18\n"
  | 5 => "4 54 55 6 19\n"
  | 6 => "5 55 56 7 20 19\n"
  | 7 => "6 56 57 8 20\n"
  | 8 => "7 57 58 9 21 20\n"
  | 9 => "8 58 59 10 21\n"
  | 10 => "9 59 60 11 22 21\n"
  | 11 => "10 60 61 12 22\n"
  | 12 => "11 61 62 13 23 22\n"
  | 13 => "12 62 63 14 23\n"
  | 14 => "13 63 64 15 24 23\n"
  | 15 => "0 24 14 64 65\n"
  | 16 => "17 18 19 20 21 22 23 24\n"
  | 17 => "0 1 2 18 16 24\n"
  | 18 => "2 3 4 19 16 17\n"
  | 19 => "4 5 6 20 16 18\n"
  | 20 => "6 7 8 21 16 19\n"
  | 21 => "8 9 10 22 16 20\n"
  | 22 => "10 11 12 23 16 21\n"
  | 23 => "12 13 14 24 16 22\n"
  | 24 => "0 17 16 23 14 15\n"
  | 25 => "26 42 49 40 50 65\n"
  | 26 => "25 65 64 27 42\n"
  | 27 => "26 64 63 28 43 42\n"
  | 28 => "27 63 62 29 43\n"
  | 29 => "28 62 61 30 44 43\n"
  | 30 => "29 61 60 31 44\n"
  | 31 => "30 60 59 32 45 44\n"
  | 32 => "31 59 58 33 45\n"
  | 33 => "32 58 57 34 46 45\n"
  | 34 => "33 57 56 35 46\n"
  | 35 => "34 56 55 36 47 46\n"
  | 36 => "35 55 54 37 47\n"
  | 37 => "36 54 53 38 48 47\n"
  | 38 => "37 53 52 39 48\n"
  | 39 => "38 52 51 40 49 48\n"
  | 40 => "25 49 39 51 50\n"
  | 41 => "42 43 44 45 46 47 48 49\n"
  | 42 => "25 26 27 43 41 49\n"
  | 43 => "27 28 29 44 41 42\n"
  | 44 => "29 30 31 45 41 43\n"
  | 45 => "31 32 33 46 41 44\n"
  | 46 => "33 34 35 47 41 45\n"
  | 47 => "35 36 37 48 41 46\n"
  | 48 => "37 38 39 49 41 47\n"
  | 49 => "25 42 41 48 39 40\n"
  | 50 => "0 65 25 40 51 1\n"
  | 51 => "1 50 40 39 52 2\n"
  | 52 => "2 51 39 38 53 3\n"
  | 53 => "3 52 38 37 54 4\n"
  | 54 => "4 53 37 36 55 5\n"
  | 55 => "5 54 36 35 56 6\n"
  | 56 => "6 55 35 34 57 7\n"
  | 57 => "7 56 34 33 58 8\n"
  | 58 => "8 57 33 32 59 9\n"
  | 59 => "9 58 32 31 60 10\n"
  | 60 => "10 59 31 30 61 11\n"
  | 61 => "11 60 30 29 62 12\n"
  | 62 => "12 61 29 28 63 13\n"
  | 63 => "13 62 28 27 64 14\n"
  | 64 => "14 63 27 26 65 15\n"
  | 65 => "0 15 64 26 25 50\n"
  | _ => ""

def rawRow (v : V) : List ℕ := (NearLinearDiamondData.rows (rowSource v)).headD []

theorem row_valid : ∀ v : V, (rawRow v).all (fun n => decide (n < 66)) = true := by
  decide +kernel

/-- Flat adjacency bytes per row; the textual decoding is
checked once, then all incidence proofs use the same decoded neighbours. -/
def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[1, 17, 24, 15, 65, 50]
  | 1 => ByteArray.mk #[0, 50, 51, 2, 17]
  | 2 => ByteArray.mk #[1, 51, 52, 3, 18, 17]
  | 3 => ByteArray.mk #[2, 52, 53, 4, 18]
  | 4 => ByteArray.mk #[3, 53, 54, 5, 19, 18]
  | 5 => ByteArray.mk #[4, 54, 55, 6, 19]
  | 6 => ByteArray.mk #[5, 55, 56, 7, 20, 19]
  | 7 => ByteArray.mk #[6, 56, 57, 8, 20]
  | 8 => ByteArray.mk #[7, 57, 58, 9, 21, 20]
  | 9 => ByteArray.mk #[8, 58, 59, 10, 21]
  | 10 => ByteArray.mk #[9, 59, 60, 11, 22, 21]
  | 11 => ByteArray.mk #[10, 60, 61, 12, 22]
  | 12 => ByteArray.mk #[11, 61, 62, 13, 23, 22]
  | 13 => ByteArray.mk #[12, 62, 63, 14, 23]
  | 14 => ByteArray.mk #[13, 63, 64, 15, 24, 23]
  | 15 => ByteArray.mk #[0, 24, 14, 64, 65]
  | 16 => ByteArray.mk #[17, 18, 19, 20, 21, 22, 23, 24]
  | 17 => ByteArray.mk #[0, 1, 2, 18, 16, 24]
  | 18 => ByteArray.mk #[2, 3, 4, 19, 16, 17]
  | 19 => ByteArray.mk #[4, 5, 6, 20, 16, 18]
  | 20 => ByteArray.mk #[6, 7, 8, 21, 16, 19]
  | 21 => ByteArray.mk #[8, 9, 10, 22, 16, 20]
  | 22 => ByteArray.mk #[10, 11, 12, 23, 16, 21]
  | 23 => ByteArray.mk #[12, 13, 14, 24, 16, 22]
  | 24 => ByteArray.mk #[0, 17, 16, 23, 14, 15]
  | 25 => ByteArray.mk #[26, 42, 49, 40, 50, 65]
  | 26 => ByteArray.mk #[25, 65, 64, 27, 42]
  | 27 => ByteArray.mk #[26, 64, 63, 28, 43, 42]
  | 28 => ByteArray.mk #[27, 63, 62, 29, 43]
  | 29 => ByteArray.mk #[28, 62, 61, 30, 44, 43]
  | 30 => ByteArray.mk #[29, 61, 60, 31, 44]
  | 31 => ByteArray.mk #[30, 60, 59, 32, 45, 44]
  | 32 => ByteArray.mk #[31, 59, 58, 33, 45]
  | 33 => ByteArray.mk #[32, 58, 57, 34, 46, 45]
  | 34 => ByteArray.mk #[33, 57, 56, 35, 46]
  | 35 => ByteArray.mk #[34, 56, 55, 36, 47, 46]
  | 36 => ByteArray.mk #[35, 55, 54, 37, 47]
  | 37 => ByteArray.mk #[36, 54, 53, 38, 48, 47]
  | 38 => ByteArray.mk #[37, 53, 52, 39, 48]
  | 39 => ByteArray.mk #[38, 52, 51, 40, 49, 48]
  | 40 => ByteArray.mk #[25, 49, 39, 51, 50]
  | 41 => ByteArray.mk #[42, 43, 44, 45, 46, 47, 48, 49]
  | 42 => ByteArray.mk #[25, 26, 27, 43, 41, 49]
  | 43 => ByteArray.mk #[27, 28, 29, 44, 41, 42]
  | 44 => ByteArray.mk #[29, 30, 31, 45, 41, 43]
  | 45 => ByteArray.mk #[31, 32, 33, 46, 41, 44]
  | 46 => ByteArray.mk #[33, 34, 35, 47, 41, 45]
  | 47 => ByteArray.mk #[35, 36, 37, 48, 41, 46]
  | 48 => ByteArray.mk #[37, 38, 39, 49, 41, 47]
  | 49 => ByteArray.mk #[25, 42, 41, 48, 39, 40]
  | 50 => ByteArray.mk #[0, 65, 25, 40, 51, 1]
  | 51 => ByteArray.mk #[1, 50, 40, 39, 52, 2]
  | 52 => ByteArray.mk #[2, 51, 39, 38, 53, 3]
  | 53 => ByteArray.mk #[3, 52, 38, 37, 54, 4]
  | 54 => ByteArray.mk #[4, 53, 37, 36, 55, 5]
  | 55 => ByteArray.mk #[5, 54, 36, 35, 56, 6]
  | 56 => ByteArray.mk #[6, 55, 35, 34, 57, 7]
  | 57 => ByteArray.mk #[7, 56, 34, 33, 58, 8]
  | 58 => ByteArray.mk #[8, 57, 33, 32, 59, 9]
  | 59 => ByteArray.mk #[9, 58, 32, 31, 60, 10]
  | 60 => ByteArray.mk #[10, 59, 31, 30, 61, 11]
  | 61 => ByteArray.mk #[11, 60, 30, 29, 62, 12]
  | 62 => ByteArray.mk #[12, 61, 29, 28, 63, 13]
  | 63 => ByteArray.mk #[13, 62, 28, 27, 64, 14]
  | 64 => ByteArray.mk #[14, 63, 27, 26, 65, 15]
  | 65 => ByteArray.mk #[0, 15, 64, 26, 25, 50]
  | _ => ByteArray.empty

def decodedRow (v : V) : List ℕ :=
  (encodedRow v).data.toList.map UInt8.toNat

theorem decoded_row (v : V) : decodedRow v = rawRow v := by
  fin_cases v <;> decide +kernel

def star (v : V) : List V := (decodedRow v).map fun n => ⟨n % 66, by omega⟩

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
    0, 0, 1, 2, 18, 19, 19, 20, 20, 21, 21, 22,
    23, 14, 15, 0, 17, 0, 17, 16, 16, 16, 16, 24,
    0, 50, 65, 64, 63, 62, 61, 44, 58, 57, 56, 47,
    54, 53, 52, 51, 50, 42, 25, 27, 43, 41, 41, 48,
    39, 25, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
    10, 12, 13, 14, 15, 0
  ]
def rank : V → ℕ := ![
    0, 1, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4,
    3, 3, 2, 1, 2, 1, 2, 3, 3, 3, 3, 2,
    1, 2, 2, 3, 4, 5, 5, 6, 6, 6, 6, 6,
    5, 5, 4, 3, 2, 4, 3, 4, 5, 5, 5, 5,
    4, 3, 1, 2, 3, 4, 4, 5, 5, 5, 5, 5,
    5, 4, 4, 3, 2, 1
  ]
def level : V → ℕ := ![
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1,
    1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 6, 5, 5, 5, 5, 5, 5,
    5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 3, 3, 3, 3, 3
  ]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v := by
  decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 384 := by
  have count : Fintype.card graph.Dart = ∑ v : V, graph.degree v := by
    exact graph.dart_card_eq_sum_degrees
  calc
    _ = ∑ v : V, graph.degree v := count
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)

def hub (i : Fin 2) : V := ![16, 41] i
def petals (i : Fin 2) : Fin 8 → V := ![
  ![17, 18, 19, 20, 21, 22, 23, 24],
  ![42, 43, 44, 45, 46, 47, 48, 49]] i
def hatRow (i : Fin 2) : List V := ![[0, 2, 4, 6, 8, 10, 12, 14], [25, 27, 29, 31, 33, 35, 37, 39]] i
def hats (i : Fin 2) : Set V := {v | v ∈ hatRow i}
instance (i : Fin 2) : DecidablePred (· ∈ hats i) := fun _ => inferInstanceAs (Decidable (_ ∈ hatRow i))
def free (i : Fin 2) : Fin 8 → V := ![
  ![1, 3, 5, 7, 9, 11, 13, 15],
  ![26, 28, 30, 32, 34, 36, 38, 40]] i

def occurrence (i : Fin 2) : MatchedWheelOccurrence.Data graph where
  n := 6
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
  change Decidable ((v = hub i ∨ ∃ j : Fin 8, v = petals i j) ∨ v ∈ hats i)
  infer_instance

instance boundaryDecidable (i : Fin 2) :
    DecidablePred (· ∈ JointWheelExterior.boundary occurrence i) := by
  intro v
  change Decidable (v ∉ (occurrence i).cluster ∧
    ∃ u : V, u ∈ (occurrence i).cluster ∧ graph.Adj u v)
  infer_instance

theorem hub_order : ∀ (i : Fin 2) (j : Fin 8),
    (rotation.vertexRotation
      (⟨(hub i, petals i j), ((occurrence i).hub_adj _).mpr ⟨j, rfl⟩⟩ : graph.Dart)).snd =
        petals i (j + 1) := by decide +kernel

theorem hub_degrees (i : Fin 2) : graph.degree (hub i) = 8 := by
  rw [degree_length]
  fin_cases i <;> decide +kernel

theorem matched_degrees : ∀ (i : Fin 2) (j : Fin 8), graph.degree (petals i j) = 6 := by
  simp_rw [degree_length]
  decide +kernel

theorem level_step : ∀ u v : V, graph.Adj u v → level v ≤ level u + 1 := by decide +kernel
theorem hub_levels : level (hub 0) = 0 ∧ level (hub 1) = 6 := by decide +kernel

theorem separated_guards : JointWheelQuotient.Separated occurrence ∧
    JointWheelExterior.NoCross occurrence :=
  JointWheelLevelSeparation.separated_guards occurrence level level_step (by decide +kernel)

def boundaryParent (i : Fin 2) : V → V := ![
  ![
    1, 1, 1, 52, 1, 54, 1, 56, 1, 59, 1, 61,
    1, 63, 1, 65, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 51, 52, 53, 54, 55, 56, 57, 60,
    61, 62, 63, 64, 65, 50
  ],
  ![
    26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26,
    26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26,
    26, 26, 26, 26, 63, 26, 61, 26, 59, 26, 57, 26,
    54, 26, 52, 26, 50, 26, 26, 26, 26, 26, 26, 26,
    26, 26, 65, 50, 51, 52, 53, 54, 55, 58, 59, 60,
    61, 62, 63, 64, 26, 26
  ]] i
def boundaryRank (i : Fin 2) : V → ℕ := ![
  ![
    0, 0, 0, 3, 0, 5, 0, 7, 0, 9, 0, 7,
    0, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 8,
    7, 6, 5, 4, 3, 2
  ],
  ![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 3, 0, 5, 0, 7, 0, 9, 0,
    7, 0, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 2, 3, 4, 5, 6, 7, 8, 8, 7, 6,
    5, 4, 3, 2, 1, 1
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
    .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c1,
    .c0, .c1, .c0, .c1, .c0, .c0, .c0, .c0, .c0, .c0, .c0, .c0,
    .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c1, .c0, .c1,
    .c0, .c1, .c0, .c1, .c0, .c1, .c1, .c1, .c1, .c1, .c1, .c1,
    .c1, .c1, .c2, .c3, .c2, .c3, .c2, .c3, .c2, .c3, .c2, .c3,
    .c2, .c3, .c2, .c3, .c2, .c3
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
    128 := by
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

theorem cluster_vertices : (∑ i : Fin 2, Nat.card (occurrence i).cluster) = 34 := by
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

theorem quotient_vertices : Nat.card (JointWheelQuotient.Vertex occurrence separated_guards.1) =
    34 := by
  have partition := JointWheelRegionCounts.vertex_count occurrence separated_guards.1
  have original_count : Nat.card V = 66 := by simp only [V, Nat.card_fin]
  rw [cluster_vertices, original_count] at partition
  norm_num at partition
  omega

theorem retained_darts : Nat.card {d : graph.Dart // QuotientDartGeometry.keep quotient d} =
    256 := by
  have partition := JointWheelRegionCounts.dart_count occurrence separated_guards.1
  have original_count : Nat.card graph.Dart = 384 := by
    rw [Nat.card_eq_fintype_card]; exact darts
  rw [removed_darts, original_count] at partition
  change Nat.card {d : graph.Dart // QuotientDartGeometry.keep quotient d} + 128 =
    384 at partition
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
end FourColor.JointWheelEightExample
