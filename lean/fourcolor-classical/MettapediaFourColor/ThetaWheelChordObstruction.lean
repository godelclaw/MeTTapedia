import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.FiniteWheelGeometry
import MettapediaFourColor.ThetaWheelCarrierRepair

/-!
# A physical cross-hat obstruction to nine local repair choices

Complete cyclic stars describe a spherical graph containing two touching
odd-wheel rims. A cross-hat edge defeats the collapsed rigid field. Each endpoint may
instead be recoloured or retained outside the cluster. For every one of
these nine choices, a proper smaller field cannot be reconstructed while
keeping the prescribed exterior field. This refutes only those operations;
it asserts neither noncolourability nor failure of all compatible choices.
-/

namespace FourColor.ThetaWheelChordObstruction

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

noncomputable section

abbrev V := Fin 38

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[1, 2, 6, 13, 7, 3]
  | 1 => ByteArray.mk #[0, 3, 9, 10, 4, 2]
  | 2 => ByteArray.mk #[0, 1, 4, 5, 6]
  | 3 => ByteArray.mk #[0, 7, 8, 9, 1]
  | 4 => ByteArray.mk #[1, 10, 16, 11, 5, 2]
  | 5 => ByteArray.mk #[2, 4, 11, 17, 12, 6]
  | 6 => ByteArray.mk #[0, 2, 5, 12, 18, 13]
  | 7 => ByteArray.mk #[0, 13, 19, 14, 8, 3]
  | 8 => ByteArray.mk #[3, 7, 14, 20, 15, 9]
  | 9 => ByteArray.mk #[1, 3, 8, 15, 21, 10]
  | 10 => ByteArray.mk #[1, 9, 21, 34, 35, 16, 4]
  | 11 => ByteArray.mk #[4, 16, 30, 14, 22, 17, 5]
  | 12 => ByteArray.mk #[5, 17, 24, 25, 18, 6]
  | 13 => ByteArray.mk #[0, 6, 18, 26, 27, 19, 7]
  | 14 => ByteArray.mk #[7, 19, 22, 11, 30, 20, 8]
  | 15 => ByteArray.mk #[8, 20, 32, 33, 21, 9]
  | 16 => ByteArray.mk #[4, 10, 35, 36, 30, 11]
  | 17 => ByteArray.mk #[5, 11, 22, 23, 24, 12]
  | 18 => ByteArray.mk #[6, 12, 25, 26, 13]
  | 19 => ByteArray.mk #[7, 13, 27, 28, 22, 14]
  | 20 => ByteArray.mk #[8, 14, 30, 31, 32, 15]
  | 21 => ByteArray.mk #[9, 15, 33, 34, 10]
  | 22 => ByteArray.mk #[11, 14, 19, 28, 23, 17]
  | 23 => ByteArray.mk #[17, 22, 28, 29, 24]
  | 24 => ByteArray.mk #[12, 17, 23, 29, 25]
  | 25 => ByteArray.mk #[12, 24, 29, 26, 18]
  | 26 => ByteArray.mk #[13, 18, 25, 29, 27]
  | 27 => ByteArray.mk #[13, 26, 29, 28, 19]
  | 28 => ByteArray.mk #[19, 27, 29, 23, 22]
  | 29 => ByteArray.mk #[23, 28, 27, 26, 25, 24]
  | 30 => ByteArray.mk #[11, 16, 36, 31, 20, 14]
  | 31 => ByteArray.mk #[20, 30, 36, 37, 32]
  | 32 => ByteArray.mk #[15, 20, 31, 37, 33]
  | 33 => ByteArray.mk #[15, 32, 37, 34, 21]
  | 34 => ByteArray.mk #[10, 21, 33, 37, 35]
  | 35 => ByteArray.mk #[10, 34, 37, 36, 16]
  | 36 => ByteArray.mk #[16, 35, 37, 31, 30]
  | 37 => ByteArray.mk #[31, 36, 35, 34, 33, 32]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 38,by omega⟩

theorem byte_bounds : ∀ v : V, (encodedRow v).data.toList.all
    (fun b => decide (b.toNat < 38)) = true := by decide +kernel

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
    0, 0, 0, 0, 1, 2, 0, 0, 3, 1, 1, 4,
    6, 0, 7, 9, 4, 5, 6, 7, 8, 9, 14, 17,
    12, 12, 13, 13, 19, 26, 14, 20, 15, 15, 10, 10,
    16, 34
  ]
def rank : V → ℕ := ![
    0, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 3,
    2, 1, 2, 3, 3, 3, 2, 2, 3, 3, 3, 4,
    3, 3, 2, 2, 3, 3, 3, 4, 4, 4, 3, 3,
    4, 4
  ]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v := by
  decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 216 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)


abbrev Mode := Fin 9

/-- Row-major finite fields, decoded without nested structure literals. -/
def byteAt (data : ByteArray) (m : Mode) (v : V) : ℕ :=
  (data.data.getD (m.val * 38 + v.val) 0).toNat

def leftState (m : Mode) : Fin 3 := ⟨m.val / 3,by omega⟩
def rightState (m : Mode) : Fin 3 := ⟨m.val % 3,by omega⟩

/-- States 0, 1 and 2 mean unchanged in the collapsed fibre, recoloured
inside it, and retained outside it, respectively. -/
theorem modes_complete : ∀ a b : Fin 3,
    ∃ m : Mode, leftState m = a ∧ rightState m = b := by decide +kernel

def active (m : Mode) : Set V := {v |
  (v.val < 10 ∧ v ≠ 2 ∧ v ≠ 3) ∨
    (v = 11 ∧ leftState m = 1) ∨ (v = 14 ∧ rightState m = 1)}

def cluster (m : Mode) : Set V := {v | v.val < 16 ∧
  ¬ (v = 11 ∧ leftState m = 2) ∧ ¬ (v = 14 ∧ rightState m = 2)}

instance (m : Mode) : DecidablePred (· ∈ active m) := by
  intro v
  change Decidable ((v.val < 10 ∧ v ≠ 2 ∧ v ≠ 3) ∨
    (v = 11 ∧ leftState m = 1) ∨ (v = 14 ∧ rightState m = 1))
  infer_instance

instance (m : Mode) : DecidablePred (· ∈ cluster m) := by
  intro v
  change Decidable (v.val < 16 ∧ ¬ (v = 11 ∧ leftState m = 2) ∧
    ¬ (v = 14 ∧ rightState m = 2))
  infer_instance

def colourBytes : ByteArray := ByteArray.mk #[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2,
    3, 1, 1, 0, 3, 1, 3, 1, 3, 2, 1, 2, 1, 3, 2, 1, 3, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 2,
    3, 2, 3, 2, 3, 2, 0, 1, 1, 0, 3, 1, 3, 1, 3, 2, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 2, 2, 2, 2, 3, 1,
    3, 1, 3, 1, 0, 2, 3, 0, 1, 3, 1, 3, 1, 2, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 2, 3, 0, 1, 3,
    1, 3, 1, 2, 2, 1, 2, 3, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 1, 2, 3, 3, 1, 3, 1, 2, 3,
    2, 0, 3, 1, 3, 1, 2, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 2, 2, 2, 2, 2, 2, 3, 1, 3, 1, 3, 1, 0, 2,
    3, 0, 1, 3, 1, 3, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 3, 0, 1, 3, 1, 3, 1, 2, 3, 1,
    3, 1, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 2, 2, 2, 2, 2, 2, 3, 0, 1, 3, 1, 3, 1, 2, 3, 1, 3, 1,
    3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0,
    2, 2, 3, 1, 1, 3, 0, 1, 3, 1, 2, 3, 2, 0, 0, 2, 3, 1, 2, 1,
    3, 0
  ]

theorem colour_encoding : colourBytes.size = 342 ∧
    ∀ m : Mode, ∀ v : V, byteAt colourBytes m v < 4 := by decide +kernel

def baseColour (m : Mode) (v : V) : Color :=
  Color.ofBits (decide (byteAt colourBytes m v / 2 = 1))
    (decide (byteAt colourBytes m v % 2 = 1))

theorem colour_constant : ∀ (m : Mode) (v : V), v ∈ cluster m → baseColour m v = 0 := by
  decide +kernel

theorem coloured_edges : ∀ (m : Mode) (v w : V), graph.Adj v w →
    baseColour m v ≠ baseColour m w ∨ v ∈ cluster m ∧ w ∈ cluster m := by
  decide +kernel

def colouring (m : Mode) :
    (SingleClusterQuotient.source (cluster m) graph).Coloring Color :=
  SingleClusterQuotient.colouringOfField (cluster m) graph 0 (baseColour m)
    (colour_constant m) (coloured_edges m)

theorem actual_field (m : Mode) (v : V) :
    colouring m (SingleClusterQuotient.quotient (cluster m) v) = baseColour m v :=
  SingleClusterQuotient.colourValue_quotient (cluster m) 0 (baseColour m) (colour_constant m) v

def blocked (m : Mode) (v : V) (c : Color) : Prop :=
  ∃ w : V, graph.Adj v w ∧ w ∉ active m ∧ baseColour m w = c

instance (m : Mode) (v : V) (c : Color) : Decidable (blocked m v c) := by
  unfold blocked
  infer_instance

def Obstruction (m : Mode) : Prop :=
  (∃ v w : V, graph.Adj v w ∧ v ∉ active m ∧ w ∉ active m ∧ baseColour m v = baseColour m w) ∨
  (∃ v : V, ∀ c : Color, blocked m v c) ∨
  (∃ v w : V, ∃ c : Color, graph.Adj v w ∧
    (∀ b : Color, b ≠ c → blocked m v b) ∧
    (∀ b : Color, b ≠ c → blocked m w b))

theorem obstruction : ∀ m : Mode, Obstruction m := by
  intro m
  fin_cases m
  · exact Or.inl ⟨11,14,by decide +kernel⟩
  · exact Or.inr (Or.inl ⟨14,by decide +kernel⟩)
  · exact Or.inr (Or.inr ⟨7,8,Color.c3,by decide +kernel⟩)
  · exact Or.inr (Or.inl ⟨11,by decide +kernel⟩)
  · exact Or.inr (Or.inr ⟨11,14,0,by decide +kernel⟩)
  · exact Or.inr (Or.inr ⟨7,8,Color.c3,by decide +kernel⟩)
  · exact Or.inr (Or.inr ⟨4,5,Color.c3,by decide +kernel⟩)
  · exact Or.inr (Or.inr ⟨4,5,Color.c3,by decide +kernel⟩)
  · exact Or.inr (Or.inr ⟨4,5,Color.c3,by decide +kernel⟩)

theorem impossible_colour (m : Mode) (full : graph.Coloring Color)
    (unchanged : ∀ w, w ∉ active m → full w = baseColour m w)
    (v : V) (c : Color) (hit : blocked m v c) (value : full v = c) : False := by
  obtain ⟨w,edge,outside,colour⟩ := hit
  apply full.valid edge
  rw [value,unchanged w outside,colour]

/-- All nine declared repairs fail on actual proper smaller colourings,
not merely on independently invented boundary lists. -/
theorem no_unchanged_reconstruction (m : Mode) :
    ¬ ∃ full : graph.Coloring Color,
      ∀ v, v ∉ active m → full v = colouring m
        (SingleClusterQuotient.quotient (cluster m) v) := by
  rintro ⟨full,same⟩
  have unchanged : ∀ v, v ∉ active m → full v = baseColour m v := by
    intro v hv
    exact (same v hv).trans (actual_field m v)
  rcases obstruction m with ⟨v,w,edge,out_v,out_w,equal⟩ |
    ⟨v,all⟩ | ⟨v,w,c,edge,force_v,force_w⟩
  · apply full.valid edge
    rw [unchanged v out_v,unchanged w out_w,equal]
  · exact impossible_colour m full unchanged v (full v) (all _) rfl
  · have value_v : full v = c := by
      by_contra different
      exact impossible_colour m full unchanged v (full v) (force_v _ different) rfl
    have value_w : full w = c := by
      by_contra different
      exact impossible_colour m full unchanged w (full w) (force_w _ different) rfl
    exact full.valid edge (value_v.trans value_w.symm)

def clusterParentBytes : ByteArray := ByteArray.mk #[
    0, 0, 0, 0, 1, 2, 0, 0, 3, 1, 1, 4, 6, 0, 7, 9, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 2, 0, 0, 3, 1, 1, 4, 6, 0, 7, 9, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 2, 0, 0, 3, 1, 1, 4, 6, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2,
    0, 0, 3, 1, 1, 4, 6, 0, 7, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0,
    3, 1, 1, 4, 6, 0, 7, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 3, 1,
    1, 4, 6, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 3, 1, 1, 0,
    6, 0, 7, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 3, 1, 1, 0, 6, 0,
    7, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 3, 1, 1, 0, 6, 0, 0, 9,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0
  ]

def clusterParent (m : Mode) (v : V) : V :=
  ⟨byteAt clusterParentBytes m v % 38,by omega⟩

def clusterRankBytes : ByteArray := ByteArray.mk #[
    0, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 3, 2, 1, 2, 3, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    1, 1, 2, 2, 1, 1, 2, 2, 2, 3, 2, 1, 2, 3, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1,
    2, 2, 1, 1, 2, 2, 2, 3, 2, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2,
    1, 1, 2, 2, 2, 3, 2, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1,
    2, 2, 2, 3, 2, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 2, 2,
    2, 3, 2, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 0,
    2, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 0, 2, 1,
    2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 0, 2, 1, 0, 3,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0
  ]

def clusterRank (m : Mode) (v : V) : ℕ := byteAt clusterRankBytes m v

theorem cluster_parents : ∀ (m : Mode) (v : V), v ∈ cluster m →
    clusterParent m v ∈ cluster m ∧
      (v ≠ 0 → graph.Adj v (clusterParent m v) ∧
        clusterRank m (clusterParent m v) < clusterRank m v) := by decide +kernel

theorem cluster_connected (m : Mode) : (graph.induce (cluster m)).Connected := by
  let root : cluster m := ⟨0,by fin_cases m <;> decide +kernel⟩
  let parent' (v : cluster m) : cluster m :=
    ⟨clusterParent m v.val,(cluster_parents m v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => clusterRank m v.val)
  intro v different
  exact (cluster_parents m v.val v.property).2 (fun same => different (Subtype.ext same))

def exteriorParentBytes : ByteArray := ByteArray.mk #[
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 30, 16, 16, 22, 26, 14, 30, 34, 14, 22,
    17, 26, 27, 19, 19, 27, 16, 30, 20, 34, 35, 16, 16, 35, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 30, 16, 16, 22, 26, 14, 30, 34, 14, 22, 17, 26, 27, 19, 19, 27,
    16, 30, 20, 34, 35, 16, 16, 35, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 16, 16, 11, 25, 22, 30, 34, 11, 17, 17, 24, 29, 19, 22, 23, 16, 30,
    20, 34, 35, 16, 16, 35, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 11, 25, 22, 30, 34, 11, 17, 17, 24, 29, 19, 22, 23, 16, 30, 20, 34,
    35, 16, 16, 35, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 11, 16,
    16, 11, 25, 14, 30, 34, 11, 17, 17, 24, 27, 19, 22, 23, 16, 30, 20, 34, 35, 16,
    16, 35
  ]

def exteriorParent (m : Mode) (v : V) : V :=
  ⟨byteAt exteriorParentBytes m v % 38,by omega⟩

def exteriorRankBytes : ByteArray := ByteArray.mk #[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 6, 3, 2, 3, 3, 4,
    5, 6, 5, 4, 4, 5, 1, 2, 3, 3, 2, 1, 1, 2, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 2, 0, 0, 4, 6, 3, 2, 3, 3, 4, 5, 6, 5, 4, 4, 5,
    1, 2, 3, 3, 2, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 2, 5, 3, 2, 3, 2, 3, 3, 4, 5, 4, 3, 4, 1, 2,
    3, 3, 2, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 2, 5, 3, 2, 3, 2, 3, 3, 4, 5, 4, 3, 4, 1, 2, 3, 3,
    2, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0,
    0, 2, 5, 3, 2, 3, 2, 3, 3, 4, 5, 4, 3, 4, 1, 2, 3, 3, 2, 1,
    1, 2
  ]

def exteriorRank (m : Mode) (v : V) : ℕ := byteAt exteriorRankBytes m v

def exteriorAllowed (m : Mode) : Prop := leftState m = 2 ∨ rightState m = 2
instance (m : Mode) : Decidable (exteriorAllowed m) := by unfold exteriorAllowed; infer_instance

theorem exterior_parents : ∀ (m : Mode), exteriorAllowed m → ∀ v : V, v ∉ cluster m →
    exteriorParent m v ∉ cluster m ∧
      (v ≠ 16 → graph.Adj v (exteriorParent m v) ∧
        exteriorRank m (exteriorParent m v) < exteriorRank m v) := by decide +kernel

theorem exterior_connected (m : Mode) (allowed : exteriorAllowed m) : (graph.induce (cluster m)ᶜ).Connected := by
  let root : {v : V // v ∉ cluster m} := ⟨16,by fin_cases m <;> decide +kernel⟩
  let parent' (v : {v : V // v ∉ cluster m}) : {v : V // v ∉ cluster m} :=
    ⟨exteriorParent m v.val,(exterior_parents m allowed v.val v.property).1⟩
  apply RankedGraphConnectivity.connected _ root parent' (fun v => exteriorRank m v.val)
  intro v different
  exact (exterior_parents m allowed v.val v.property).2 (fun same => different (Subtype.ext same))

theorem planar_smaller (m : Mode) (allowed : exteriorAllowed m) :
    (QuotientDartGeometry.carrier rotation triangular
      (SingleClusterQuotient.quotient (cluster m))).Planar := by
  apply (SingleClusterCarrier.planar_and_faithful rotation triangular sphere (cluster m)
    (cluster_connected m) (exterior_connected m allowed) ?_).1
  refine ⟨4,by fin_cases m <;> decide +kernel,16,by fin_cases m <;> decide +kernel,?_⟩
  decide +kernel

theorem degree_domain : ∀ v : V, graph.degree v = 5 ∨ graph.degree v = 6 ∨ graph.degree v = 7 := by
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
end FourColor.ThetaWheelChordObstruction
