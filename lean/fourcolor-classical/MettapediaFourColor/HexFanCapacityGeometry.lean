import MettapediaFourColor.FiniteStarRotation
import MettapediaFourColor.FanRepairCapacity

/-!
# A native forty-two-vertex sphere and its central triangles

This is the frequency-two triangular subdivision of the icosahedron. The
complete cyclic adjacency is checked directly. The twenty central triangles
pack every degree-six vertex exactly twice, while any hexagonal fan can
reach at most one degree-five vertex with its two parity endpoints.
No colouring data or search certificate is used.
-/
namespace FourColor.HexFanCapacityGeometry
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap
open GoertzelV24FaceDualConnectedness EulerianSphere
open scoped BigOperators
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false
noncomputable section
abbrev V := Fin 42

def encodedRow (v : V) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[1, 17, 10, 7, 2]
  | 1 => ByteArray.mk #[0, 2, 3, 5, 16, 17]
  | 2 => ByteArray.mk #[0, 7, 8, 4, 3, 1]
  | 3 => ByteArray.mk #[1, 2, 4, 39, 32, 5]
  | 4 => ByteArray.mk #[2, 8, 40, 39, 3]
  | 5 => ByteArray.mk #[1, 3, 32, 24, 16]
  | 6 => ByteArray.mk #[11, 12, 41, 8, 7]
  | 7 => ByteArray.mk #[0, 10, 11, 6, 8, 2]
  | 8 => ByteArray.mk #[2, 7, 6, 41, 40, 4]
  | 9 => ByteArray.mk #[10, 18, 21, 13, 11]
  | 10 => ByteArray.mk #[0, 17, 18, 9, 11, 7]
  | 11 => ByteArray.mk #[10, 9, 13, 12, 6, 7]
  | 12 => ByteArray.mk #[11, 13, 14, 38, 41, 6]
  | 13 => ByteArray.mk #[11, 9, 21, 22, 14, 12]
  | 14 => ByteArray.mk #[12, 13, 22, 30, 38]
  | 15 => ByteArray.mk #[16, 25, 20, 18, 17]
  | 16 => ByteArray.mk #[1, 5, 24, 25, 15, 17]
  | 17 => ByteArray.mk #[0, 1, 16, 15, 18, 10]
  | 18 => ByteArray.mk #[10, 17, 15, 20, 21, 9]
  | 19 => ByteArray.mk #[20, 26, 29, 22, 21]
  | 20 => ByteArray.mk #[15, 25, 26, 19, 21, 18]
  | 21 => ByteArray.mk #[13, 9, 18, 20, 19, 22]
  | 22 => ByteArray.mk #[13, 21, 19, 29, 30, 14]
  | 23 => ByteArray.mk #[24, 33, 28, 26, 25]
  | 24 => ByteArray.mk #[16, 5, 32, 33, 23, 25]
  | 25 => ByteArray.mk #[15, 16, 24, 23, 26, 20]
  | 26 => ByteArray.mk #[19, 20, 25, 23, 28, 29]
  | 27 => ByteArray.mk #[28, 34, 37, 30, 29]
  | 28 => ByteArray.mk #[23, 33, 34, 27, 29, 26]
  | 29 => ByteArray.mk #[19, 26, 28, 27, 30, 22]
  | 30 => ByteArray.mk #[14, 22, 29, 27, 37, 38]
  | 31 => ByteArray.mk #[32, 39, 36, 34, 33]
  | 32 => ByteArray.mk #[24, 5, 3, 39, 31, 33]
  | 33 => ByteArray.mk #[23, 24, 32, 31, 34, 28]
  | 34 => ByteArray.mk #[27, 28, 33, 31, 36, 37]
  | 35 => ByteArray.mk #[36, 40, 41, 38, 37]
  | 36 => ByteArray.mk #[31, 39, 40, 35, 37, 34]
  | 37 => ByteArray.mk #[27, 34, 36, 35, 38, 30]
  | 38 => ByteArray.mk #[12, 14, 30, 37, 35, 41]
  | 39 => ByteArray.mk #[3, 4, 40, 36, 31, 32]
  | 40 => ByteArray.mk #[35, 36, 39, 4, 8, 41]
  | 41 => ByteArray.mk #[12, 38, 35, 40, 8, 6]
  | _ => ByteArray.empty

def star (v : V) : List V :=
  (encodedRow v).data.toList.map fun b => ⟨b.toNat % 42,by omega⟩

theorem byte_bounds : ∀ v : V, (encodedRow v).data.toList.all
    (fun b => decide (b.toNat < 42)) = true := by decide +kernel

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
  0, 0, 0, 1, 2, 1, 7, 0, 2, 10, 0, 7, 6, 11, 12, 17, 1, 0, 10, 21, 18,
  9, 13, 24, 5, 16, 25, 34, 33, 26, 38, 39, 3, 32, 31, 40, 39, 36, 41, 3, 4, 8]
def rank : V → ℕ := ![
  0, 1, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 3, 3, 4, 2, 2, 1, 2, 4, 3,
  3, 4, 4, 3, 3, 4, 6, 5, 5, 5, 4, 3, 4, 5, 4, 4, 5, 4, 3, 3, 3]

theorem descending : ∀ v : V, v ≠ 0 → parent v ∈ star v ∧ rank (parent v) < rank v := by
  decide +kernel

theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless 0 parent rank descending

theorem degree_length (v : V) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v

theorem darts : Fintype.card graph.Dart = 240 := by
  calc
    _ = ∑ v : V, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : V, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel

theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic
    (by change Fintype.card graph.Dart + 12 = 6 * Fintype.card V; rw [darts]; decide)


abbrev R := rotation.toRotationSystem

theorem native_geometry : Geometry R := ofSimple rotation sphere

theorem native_degree (v : V) : degree R v = (star v).length := by
  change (Finset.univ.filter fun d : graph.Dart => d.fst = v).card = _
  rw [graph.dart_fst_fiber_card_eq_degree]
  exact degree_length v

theorem primal : rotationPrimalGraph R = graph := by
  ext u v
  constructor
  · rintro ⟨d,rfl,rfl⟩
    exact d.adj
  · intro adjacent
    exact ⟨⟨(u,v),adjacent⟩,rfl,rfl⟩

def defects : Finset V := Finset.univ.filter fun v => (star v).length = 5

theorem twelve : defects.card = 12 := by decide +kernel

theorem degrees : ∀ v : V, (star v).length = 5 ∨ (star v).length = 6 := by
  decide +kernel

def blocks : Fin 20 → Finset V := ![
  {1, 3, 2},
  {7, 2, 8},
  {10, 7, 11},
  {12, 13, 11},
  {16, 1, 17},
  {18, 17, 10},
  {20, 18, 21},
  {13, 22, 21},
  {24, 16, 25},
  {26, 25, 20},
  {28, 26, 29},
  {22, 30, 29},
  {32, 24, 33},
  {34, 33, 28},
  {36, 34, 37},
  {30, 38, 37},
  {3, 32, 39},
  {40, 39, 36},
  {8, 40, 41},
  {38, 12, 41}]

theorem blocks_clique : ∀ b : Fin 20, ∀ x : V, x ∈ blocks b →
    ∀ y : V, y ∈ blocks b → x ≠ y → graph.Adj x y := by decide +kernel

theorem twice : ∀ v : V, (star v).length = 6 →
    (∑ b : Fin 20, (if v ∈ blocks b then 1 else 0 : ℕ)) = 2 := by
  decide +kernel

theorem one_defect_per_fan : ∀ d : graph.Dart, (star d.fst).length = 6 →
    (∑ v ∈ defects, FanHoleStar.parityContribution (n := 6) R d v) ≤ 1 := by
  decide +kernel

end
end FourColor.HexFanCapacityGeometry
