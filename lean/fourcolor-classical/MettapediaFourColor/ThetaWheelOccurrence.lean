import MettapediaFourColor.ThetaWheelListRepair
import MettapediaFourColor.SingleClusterQuotient
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Actual occurrence data for a coupled-rim reduction

The active induced graph is a theta with a shared junction edge. The
cluster is connected, its unrecoloured vertices are independent, and the
complete external star of every active vertex is specified. Junctions
meet only the cluster; internal path vertices may additionally meet one
actual free vertex. All fields are geometric, with no colouring choices.
-/

namespace FourColor.ThetaWheelOccurrence

open SimpleGraph

structure Data {V : Type*} (G : SimpleGraph V) where
  p : ℕ
  q : ℕ
  petal : ThetaWheelListRepair.graph p q ↪g G
  cluster : Set V
  active_inside : ∀ i, petal i ∈ cluster
  cluster_connected : (G.induce cluster).Connected
  rigid_independent : ∀ v ∈ cluster, v ∉ Set.range petal →
    ∀ w ∈ cluster, w ∉ Set.range petal → ¬ G.Adj v w
  upper_free : Fin (p + 1) → V
  lower_free : Fin (q + 1) → V
  upper_free_outside : ∀ i, upper_free i ∉ cluster
  lower_free_outside : ∀ i, lower_free i ∉ cluster
  upper_free_adj : ∀ i, G.Adj (petal (.inr (.inl i))) (upper_free i)
  lower_free_adj : ∀ i, G.Adj (petal (.inr (.inr i))) (lower_free i)
  junction_ports : ∀ b v, G.Adj (petal (.inl b)) v →
    v ∉ Set.range petal → v ∈ cluster
  upper_ports : ∀ i v, G.Adj (petal (.inr (.inl i))) v →
    v ∉ Set.range petal → v ∈ cluster ∨ v = upper_free i
  lower_ports : ∀ i v, G.Adj (petal (.inr (.inr i))) v →
    v ∉ Set.range petal → v ∈ cluster ∨ v = lower_free i

namespace Data

variable {V : Type*} {G : SimpleGraph V} (P : Data G)

abbrev Index := ThetaWheelListRepair.Vertex P.p P.q

def active : Set V := Set.range P.petal

abbrev Vertex := SingleClusterQuotient.Vertex P.cluster

noncomputable def quotient : V → P.Vertex := SingleClusterQuotient.quotient P.cluster

noncomputable def source : SimpleGraph P.Vertex := G.map P.quotient

theorem quotient_active (i : P.Index) : P.quotient (P.petal i) = none :=
  SingleClusterQuotient.quotient_inside P.cluster (P.active_inside i)

theorem quotient_inside {v : V} (h : v ∈ P.cluster) : P.quotient v = none :=
  SingleClusterQuotient.quotient_inside P.cluster h

theorem cluster_nonempty : P.cluster.Nonempty := ⟨P.petal (.inl false),P.active_inside _⟩

theorem quotient_surjective : Function.Surjective P.quotient :=
  SingleClusterQuotient.surjective P.cluster P.cluster_nonempty

theorem strict_darts [Finite V] :
    Nat.card {d : G.Dart // QuotientDartGeometry.keep P.quotient d} < Nat.card G.Dart := by
  let edge : G.Dart := ⟨(P.petal (.inl false),P.petal (.inl true)),
    P.petal.map_rel_iff.mpr (by change (false : Bool) ≠ true; decide +kernel)⟩
  classical
  let : Fintype V := Fintype.ofFinite _
  let : Fintype G.Dart := Fintype.ofFinite _
  let : Fintype {d : G.Dart // QuotientDartGeometry.keep P.quotient d} := Fintype.ofFinite _
  have removed : ¬ QuotientDartGeometry.keep P.quotient edge := by
    change ¬ P.quotient (P.petal (.inl false)) ≠ P.quotient (P.petal (.inl true))
    rw [P.quotient_active,P.quotient_active]
    exact not_not.mpr rfl
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_lt (x := edge) removed

end Data
end FourColor.ThetaWheelOccurrence
