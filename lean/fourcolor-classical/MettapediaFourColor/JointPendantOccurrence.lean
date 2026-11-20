import MettapediaFourColor.JointPendantCycleRepair
import MettapediaFourColor.SingleClusterQuotient

/-!
# Actual geometric occurrences of the joint pendant operation

Complete external stars are supplied for the ring, internal path vertices
and terminal vertices. The first two paths share actual exterior vertices.
The rigid part of the connected cluster is independent. No colouring or
successful choice is a field of the occurrence.
-/
namespace FourColor.JointPendantOccurrence
open SimpleGraph JointPendantCycleRepair

universe u

structure Data {V : Type u} (G : SimpleGraph V) {n : ℕ} (other : Fin n → ℕ) where
  point : graph other ↪g G
  cluster : Set V
  point_inside : ∀ i, point i ∈ cluster
  connected : (G.induce cluster).Connected
  rigid_independent : ∀ v ∈ cluster, v ∉ Set.range point →
    ∀ w ∈ cluster, w ∉ Set.range point → ¬ G.Adj v w
  blocked : ∀ i : Fin (n + 2), Fin (length other i) → V
  left : Fin (n + 2) → V
  right : Fin (n + 2) → V
  first_same : blocked 0 0 = left 0
  shared : right 0 = left 1
  left_outside : ∀ i, left i ∉ cluster
  right_outside : ∀ i, right i ∉ cluster
  left_adj : ∀ i, G.Adj (point (.inr ⟨i,Fin.last (length other i)⟩)) (left i)
  right_adj : ∀ i, G.Adj (point (.inr ⟨i,Fin.last (length other i)⟩)) (right i)
  ring_ports : ∀ i v, G.Adj (point (.inl i)) v → v ∉ Set.range point → v ∈ cluster
  internal_ports : ∀ i (j : Fin (length other i)) v,
    G.Adj (point (.inr ⟨i,j.castSucc⟩)) v → v ∉ Set.range point →
      v ∈ cluster ∨ v = blocked i j
  leaf_ports : ∀ i v, G.Adj (point (.inr ⟨i,Fin.last (length other i)⟩)) v →
    v ∉ Set.range point → v ∈ cluster ∨ v = left i ∨ v = right i

namespace Data
variable {V : Type u} {G : SimpleGraph V} {n : ℕ} {other : Fin n → ℕ} (P : Data G other)

def active : Set V := Set.range P.point

abbrev Vertex := SingleClusterQuotient.Vertex P.cluster

noncomputable def quotient : V → P.Vertex := SingleClusterQuotient.quotient P.cluster

noncomputable def source : SimpleGraph P.Vertex := G.map P.quotient

theorem quotient_point (i) : P.quotient (P.point i) = none :=
  SingleClusterQuotient.quotient_inside P.cluster (P.point_inside i)

theorem quotient_inside {v : V} (inside : v ∈ P.cluster) : P.quotient v = none :=
  SingleClusterQuotient.quotient_inside P.cluster inside

theorem nonempty : P.cluster.Nonempty := ⟨P.point (.inl 0),P.point_inside _⟩

theorem surjective : Function.Surjective P.quotient :=
  SingleClusterQuotient.surjective P.cluster P.nonempty

theorem strict_darts [Finite V] :
    Nat.card {d : G.Dart // QuotientDartGeometry.keep P.quotient d} < Nat.card G.Dart := by
  classical
  have adjacent : (graph other).Adj (.inl 0) (.inl 1) :=
    cycleGraph_adj.mpr (Or.inr (by simp))
  let edge : G.Dart := ⟨(P.point (.inl 0),P.point (.inl 1)),P.point.map_rel_iff.mpr adjacent⟩
  let : Fintype V := Fintype.ofFinite _
  let : Fintype G.Dart := Fintype.ofFinite _
  let : Fintype {d : G.Dart // QuotientDartGeometry.keep P.quotient d} := Fintype.ofFinite _
  have removed : ¬ QuotientDartGeometry.keep P.quotient edge := by
    change ¬ P.quotient (P.point (.inl 0)) ≠ P.quotient (P.point (.inl 1))
    rw [P.quotient_point,P.quotient_point]
    exact not_not.mpr rfl
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_lt (x := edge) removed

end Data
end FourColor.JointPendantOccurrence
