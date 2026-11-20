import MettapediaFourColor.CoherentThetaListRepair
import MettapediaFourColor.SingleClusterQuotient

/-!
# Actual occurrences of a theta with a shared spoke

The active induced graph has two junctions, a five-vertex upper path, an
arbitrary lower path, and one auxiliary spoke. The port lists contain every
external neighbour. All observed edges and cluster assumptions are geometric;
there is no assumed successful colouring choice.
-/
namespace FourColor.CoherentThetaOccurrence
open SimpleGraph

universe u

def Ports {V : Type u} {q : ℕ} (outside : Fin 7 → V)
    (bottom : Fin (q + 1) → V) : CoherentThetaListRepair.Vertex q → V → Prop
  | none, v => v = outside 2 ∨ v = outside 3
  | some (.inl _), _ => False
  | some (.inr (.inl i)), v =>
      (i = 0 ∧ v = outside 0) ∨
      (i = 1 ∧ (v = outside 0 ∨ v = outside 1)) ∨
      ((i = 3 ∨ i = 4) ∧ v = outside 4)
  | some (.inr (.inr i)), v => v = bottom i

instance {V : Type u} [DecidableEq V] {q : ℕ} (outside : Fin 7 → V)
    (bottom : Fin (q + 1) → V) : ∀ i v, Decidable (Ports outside bottom i v) := by
  rintro (_ | (b | (i | i))) v <;> dsimp only [Ports] <;> infer_instance

structure Data {V : Type u} (G : SimpleGraph V) (q : ℕ) where
  point : CoherentThetaListRepair.graph q ↪g G
  cluster : Set V
  point_inside : ∀ i, point i ∈ cluster
  connected : (G.induce cluster).Connected
  rigid_independent : ∀ v ∈ cluster, v ∉ Set.range point →
    ∀ w ∈ cluster, w ∉ Set.range point → ¬ G.Adj v w
  outside : Fin 7 → V
  bottom : Fin (q + 1) → V
  outside_cluster : ∀ i, outside i ∉ cluster
  bottom_cluster : ∀ i, bottom i ∉ cluster
  outside_attached : ∀ i, ∃ v ∈ cluster, G.Adj v (outside i)
  bottom_attached : ∀ i, ∃ v ∈ cluster, G.Adj v (bottom i)
  edges : G.Adj (outside 0) (outside 1) ∧ G.Adj (outside 2) (outside 1) ∧
    G.Adj (outside 3) (outside 5) ∧ G.Adj (outside 5) (outside 6) ∧
    G.Adj (outside 5) (outside 4) ∧ G.Adj (outside 6) (outside 4) ∧
    G.Adj (bottom (Fin.last q)) (outside 6)
  ports : ∀ i v, G.Adj (point i) v → v ∉ Set.range point →
    v ∈ cluster ∨ Ports outside bottom i v

namespace Data
variable {V : Type u} {G : SimpleGraph V} {q : ℕ} (P : Data G q)

def active : Set V := Set.range P.point

abbrev Vertex := SingleClusterQuotient.Vertex P.cluster

noncomputable def quotient : V → P.Vertex := SingleClusterQuotient.quotient P.cluster

noncomputable def source : SimpleGraph P.Vertex := G.map P.quotient

theorem quotient_point (i) : P.quotient (P.point i) = none :=
  SingleClusterQuotient.quotient_inside P.cluster (P.point_inside i)

theorem quotient_inside {v : V} (inside : v ∈ P.cluster) : P.quotient v = none :=
  SingleClusterQuotient.quotient_inside P.cluster inside

theorem nonempty : P.cluster.Nonempty := ⟨P.point none, P.point_inside _⟩

theorem surjective : Function.Surjective P.quotient :=
  SingleClusterQuotient.surjective P.cluster P.nonempty

theorem strict_darts [Finite V] :
    Nat.card {d : G.Dart // QuotientDartGeometry.keep P.quotient d} < Nat.card G.Dart := by
  classical
  have adjacent : (CoherentThetaListRepair.graph q).Adj
      (some (.inl false)) (some (.inl true)) := by
    change false ≠ true
    decide
  let edge : G.Dart := ⟨(P.point (some (.inl false)), P.point (some (.inl true))),
    P.point.map_rel_iff.mpr adjacent⟩
  let : Fintype V := Fintype.ofFinite _
  let : Fintype G.Dart := Fintype.ofFinite _
  let : Fintype {d : G.Dart // QuotientDartGeometry.keep P.quotient d} := Fintype.ofFinite _
  have removed : ¬ QuotientDartGeometry.keep P.quotient edge := by
    change ¬ P.quotient (P.point (some (.inl false))) ≠
      P.quotient (P.point (some (.inl true)))
    rw [P.quotient_point, P.quotient_point]
    exact not_not.mpr rfl
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_lt (x := edge) removed

end Data
end FourColor.CoherentThetaOccurrence
