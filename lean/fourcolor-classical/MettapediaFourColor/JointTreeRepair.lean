import MettapediaFourColor.TreeBoundaryGraph
import MettapediaFourColor.SingleClusterQuotient

/-!
# Complete shared reconstruction through an actual tree occurrence

The occurrence records graph geometry and every external port. A hypothetical
failure has the explicit forced-edge field described by the tree theorem.
Excluding that field is a separate obligation on the actual outside graph;
no favourable colouring choice or exclusion premise is stored in the
occurrence. The control consumer proves the exclusion from actual edges.
-/
namespace FourColor.JointTreeRepair
open SimpleGraph TreeBoundaryRepair TreeBoundaryGraph

universe u

structure Data {V : Type u} (G : SimpleGraph V) (l m r : Shape) where
  point : junctionGraph l m r ↪g G
  cluster : Set V
  point_inside : ∀ i, point i ∈ cluster
  connected : (G.induce cluster).Connected
  rigid_independent : ∀ v ∈ cluster, v ∉ Set.range point →
    ∀ w ∈ cluster, w ∉ Set.range point → ¬ G.Adj v w
  left : Observation V l
  middle : Observation V m
  right : Observation V r
  complete_ports : ∀ i v, G.Adj (point i) v → v ∉ Set.range point →
    v ∈ cluster ∨ v ∈ junctionPorts left middle right i

namespace Data
variable {V : Type u} {G : SimpleGraph V} {l m r : Shape} (P : Data G l m r)

def active : Set V := Set.range P.point
abbrev Vertex := SingleClusterQuotient.Vertex P.cluster
noncomputable def quotient : V → P.Vertex := SingleClusterQuotient.quotient P.cluster
noncomputable def source : SimpleGraph P.Vertex := G.map P.quotient

theorem quotient_point (i) : P.quotient (P.point i) = none :=
  SingleClusterQuotient.quotient_inside P.cluster (P.point_inside i)

theorem quotient_inside {v : V} (inside : v ∈ P.cluster) : P.quotient v = none :=
  SingleClusterQuotient.quotient_inside P.cluster inside

theorem nonempty : P.cluster.Nonempty := ⟨P.point none,P.point_inside _⟩

theorem strict_darts [Finite V] :
    Nat.card {d : G.Dart // QuotientDartGeometry.keep P.quotient d} < Nat.card G.Dart := by
  classical
  let edge : G.Dart := ⟨(P.point none,P.point (some (.inl (root l)))),
    P.point.map_rel_iff.mpr rfl⟩
  let : Fintype V := Fintype.ofFinite _
  let : Fintype G.Dart := Fintype.ofFinite _
  let : Fintype {d : G.Dart // QuotientDartGeometry.keep P.quotient d} := Fintype.ofFinite _
  have removed : ¬ QuotientDartGeometry.keep P.quotient edge := by
    change ¬ P.quotient (P.point none) ≠ P.quotient (P.point (some (.inl (root l))))
    rw [P.quotient_point,P.quotient_point]
    exact not_not.mpr rfl
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_lt (x := edge) removed

def CriticalField (C : P.source.Coloring Color) : Prop :=
  let value := fun v => C (P.quotient v)
  ∃ a b c, Critical (C none) l (observe value l P.left) a ∧
    Critical (C none) m (observe value m P.middle) b ∧
    Critical (C none) r (observe value r P.right) c ∧ Apart (C none) a b c

end Data

noncomputable section
variable {V : Type u} {G : SimpleGraph V} {l m r : Shape} (P : Data G l m r)

theorem reconstruct_of_noCritical (C : P.source.Coloring Color) (reject : ¬ P.CriticalField C) :
    ∃ full : G.Coloring Color, ∀ v, v ∉ P.active → full v = C (P.quotient v) := by
  classical
  let value (v : V) := C (P.quotient v)
  obtain ⟨c,f,g,k,valid⟩ := junction_repair (C none)
    (observe value l P.left) (observe value m P.middle) (observe value r P.right) reject
  let field := junctionField c f g k
  obtain ⟨away,avoids,proper⟩ := junction_interpretation (C none) c
    (observe value l P.left) (observe value m P.middle) (observe value r P.right) f g k valid
  have ports (i) (v : V) (edge : G.Adj (P.point i) v) (kept : v ∉ P.active) :
      field i ≠ value v := by
    rcases P.complete_ports i v edge kept with inside | observed
    · change field i ≠ C (P.quotient v)
      rw [P.quotient_inside inside]
      exact away i
    · apply avoids i (value v)
      rw [junctionPorts_observe]
      exact List.mem_map.mpr ⟨v,observed,rfl⟩
  let whole (v : V) := if h : ∃ i, P.point i = v then field h.choose else value v
  have active_value (i) : whole (P.point i) = field i := by
    have h : ∃ j, P.point j = P.point i := ⟨i,rfl⟩
    simp only [whole,dite_eq_left h]
    exact congrArg field (P.point.injective h.choose_spec)
  have kept_value (v) (outside : v ∉ P.active) : whole v = value v := dite_eq_right outside
  have valid_edges {v w : V} (edge : G.Adj v w) : whole v ≠ whole w := by
    by_cases hv : v ∈ P.active
    · obtain ⟨i,rfl⟩ := hv
      rw [active_value]
      by_cases hw : w ∈ P.active
      · obtain ⟨j,rfl⟩ := hw
        rw [active_value]
        exact proper i j (P.point.map_rel_iff.mp edge)
      · rw [kept_value w hw]
        exact ports i w edge hw
    · rw [kept_value v hv]
      by_cases hw : w ∈ P.active
      · obtain ⟨j,rfl⟩ := hw
        rw [active_value]
        exact (ports j v edge.symm hv).symm
      · rw [kept_value w hw]
        apply C.valid
        apply SimpleGraph.map_adj_apply' edge
        intro same
        rcases (SingleClusterQuotient.quotient_eq P.cluster).mp same with same | ⟨iv,iw⟩
        · exact edge.ne same
        · exact P.rigid_independent v iv hv w iw hw edge
  exact ⟨.mk whole (fun edge => valid_edges edge),kept_value⟩

end
end FourColor.JointTreeRepair
