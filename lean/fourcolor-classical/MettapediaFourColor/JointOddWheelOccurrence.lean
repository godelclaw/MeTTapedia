import MettapediaFourColor.JointOddBoundaryChoice
import MettapediaFourColor.SingleClusterQuotient

/-!
# Geometric data for a ring with jointly repaired outer spokes

Ring vertices may share auxiliary spokes, or observe retained exterior
vertices. Their actual induced graph and complete external stars are
specified. A connected cluster has independent rigid vertices. Its outer
comparison cycle consists of actual edges or actual two-edge auxiliary
paths; every comparison vertex is observed by a retained slot or a spoke.
All fields concern geometry. No successful colouring choice is assumed.
-/
namespace FourColor.JointOddWheelOccurrence
open SimpleGraph

universe u

def graph {V P : Type u} {n : ℕ} (slot : Fin (n + 2) → V ⊕ P) :
    SimpleGraph (Fin (n + 2) ⊕ P) where
  Adj
    | .inl i, .inl j => (cycleGraph (n + 2)).Adj i j
    | .inl i, .inr p | .inr p, .inl i => slot i = .inr p
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (i | p) (j | q) edge
    · exact (cycleGraph _).adj_symm edge
    · exact edge
    · exact edge
    · exact edge⟩
  loopless := ⟨by
    rintro (i | p) edge
    · exact (cycleGraph _).loopless.irrefl _ edge
    · exact edge⟩

instance {V P : Type u} [DecidableEq V] [DecidableEq P] {n : ℕ}
    (slot : Fin (n + 2) → V ⊕ P) : DecidableRel (graph slot).Adj := by
  rintro (i | p) (j | q) <;> dsimp only [graph] <;> infer_instance

structure Data {V : Type u} (G : SimpleGraph V) where
  n : ℕ
  m : ℕ
  Aux : Type u
  slot : Fin (n + 2) → V ⊕ Aux
  point : graph slot ↪g G
  cluster : Set V
  point_inside : ∀ i, point i ∈ cluster
  connected : (G.induce cluster).Connected
  rigid_independent : ∀ v ∈ cluster, v ∉ Set.range point →
    ∀ w ∈ cluster, w ∉ Set.range point → ¬ G.Adj v w
  retained_outside : ∀ i v, slot i = .inl v → v ∉ cluster
  retained_attached : ∀ i v, slot i = .inl v → G.Adj (point (.inl i)) v
  anchor : ∃ i v, slot i = .inl v
  used : ∀ p, ∃ i, slot i = .inr p
  boundary : Fin (m + 2) → V
  boundary_outside : ∀ i, boundary i ∉ cluster
  boundary_attached : ∀ i, ∃ v ∈ cluster, G.Adj v (boundary i)
  left : Aux → Fin (m + 2)
  right : Aux → Fin (m + 2)
  left_adj : ∀ p, G.Adj (point (.inr p)) (boundary (left p))
  right_adj : ∀ p, G.Adj (point (.inr p)) (boundary (right p))
  odd : Odd (m + 2)
  link : ∀ i, G.Adj (boundary i) (boundary (i + 1)) ∨
    ∃ p, left p = i ∧ right p = i + 1
  cover : ∀ i, (∃ k v, slot k = .inl v ∧ G.Adj (boundary i) v) ∨
    ∃ p, left p = i ∨ right p = i
  ring_ports : ∀ i v, G.Adj (point (.inl i)) v → v ∉ Set.range point →
    v ∈ cluster ∨ ∃ w, slot i = .inl w ∧ v = w
  aux_ports : ∀ p v, G.Adj (point (.inr p)) v → v ∉ Set.range point →
    v ∈ cluster ∨ v = boundary (left p) ∨ v = boundary (right p)

namespace Data
variable {V : Type u} {G : SimpleGraph V} (P : Data G)

def active : Set V := Set.range P.point

abbrev Vertex := SingleClusterQuotient.Vertex P.cluster

noncomputable def quotient : V → P.Vertex := SingleClusterQuotient.quotient P.cluster

noncomputable def source : SimpleGraph P.Vertex := G.map P.quotient

theorem quotient_point (i) : P.quotient (P.point i) = none :=
  SingleClusterQuotient.quotient_inside P.cluster (P.point_inside i)

theorem quotient_inside {v : V} (inside : v ∈ P.cluster) : P.quotient v = none :=
  SingleClusterQuotient.quotient_inside P.cluster inside

theorem nonempty : P.cluster.Nonempty := ⟨P.point (.inl 0), P.point_inside _⟩

theorem surjective : Function.Surjective P.quotient :=
  SingleClusterQuotient.surjective P.cluster P.nonempty

theorem strict_darts [Finite V] :
    Nat.card {d : G.Dart // QuotientDartGeometry.keep P.quotient d} < Nat.card G.Dart := by
  classical
  have adjacent : (graph P.slot).Adj (.inl 0) (.inl 1) := by
    exact cycleGraph_adj.mpr (Or.inr (by simp))
  let edge : G.Dart := ⟨(P.point (.inl 0), P.point (.inl 1)),
    P.point.map_rel_iff.mpr adjacent⟩
  let : Fintype V := Fintype.ofFinite _
  let : Fintype G.Dart := Fintype.ofFinite _
  let : Fintype {d : G.Dart // QuotientDartGeometry.keep P.quotient d} := Fintype.ofFinite _
  have removed : ¬ QuotientDartGeometry.keep P.quotient edge := by
    change ¬ P.quotient (P.point (.inl 0)) ≠ P.quotient (P.point (.inl 1))
    rw [P.quotient_point, P.quotient_point]
    exact not_not.mpr rfl
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_lt (x := edge) removed

end Data
end FourColor.JointOddWheelOccurrence
