import MettapediaFourColor.JointOddWheelOccurrence
import MettapediaFourColor.CycleBoundaryRepair

/-!
# One shared flexible spoke repairs a cycle of arbitrary circumference

The cycle and its auxiliary vertex are actual induced subgraphs. Every
external cycle neighbour either lies in the contracted rigid cluster or
is the single vertex observed by that slot. The auxiliary has just one
external neighbour. Its one shared colour avoids that observation and
one retained anchor, so the forbidden cycle colours are nonconstant.
The existing greedy cut law then reconstructs one complete colouring.
-/
namespace FourColor.FlexibleWheel

open SimpleGraph Color
noncomputable section

structure Data {V : Type} (G : SimpleGraph V) where
  n : ℕ
  slot : Fin (n + 2) → V ⊕ Unit
  point : JointOddWheelOccurrence.graph slot ↪g G
  cluster : Set V
  point_inside : ∀ i, point i ∈ cluster
  connected : (G.induce cluster).Connected
  rigid_independent : ∀ v ∈ cluster, v ∉ Set.range point →
    ∀ w ∈ cluster, w ∉ Set.range point → ¬ G.Adj v w
  retained_outside : ∀ i v, slot i = .inl v → v ∉ cluster
  retained_attached : ∀ i v, slot i = .inl v → G.Adj (point (.inl i)) v
  anchor : ∃ i v, slot i = .inl v
  used : ∃ i, slot i = .inr ()
  tip : V
  ring_ports : ∀ i v, G.Adj (point (.inl i)) v → v ∉ Set.range point →
    v ∈ cluster ∨ ∃ w, slot i = .inl w ∧ v = w
  flex_ports : ∀ v, G.Adj (point (.inr ())) v → v ∉ Set.range point →
    v ∈ cluster ∨ v = tip

namespace Data
variable {V : Type} {G : SimpleGraph V} (P : Data G)

def active : Set V := Set.range P.point
abbrev Vertex := SingleClusterQuotient.Vertex P.cluster
noncomputable def quotient : V → P.Vertex := SingleClusterQuotient.quotient P.cluster
noncomputable def source : SimpleGraph P.Vertex := G.map P.quotient

theorem quotient_inside {v : V} (inside : v ∈ P.cluster) : P.quotient v = none :=
  SingleClusterQuotient.quotient_inside P.cluster inside

theorem nonempty : P.cluster.Nonempty := ⟨P.point (.inl 0),P.point_inside _⟩

theorem strict_darts [Finite V] :
    Nat.card {d : G.Dart // QuotientDartGeometry.keep P.quotient d} < Nat.card G.Dart := by
  classical
  have adjacent : (JointOddWheelOccurrence.graph P.slot).Adj (.inl 0) (.inl 1) :=
    cycleGraph_adj.mpr (Or.inr (by simp))
  let edge : G.Dart := ⟨(P.point (.inl 0),P.point (.inl 1)),
    P.point.map_rel_iff.mpr adjacent⟩
  let : Fintype V := Fintype.ofFinite _
  let : Fintype G.Dart := Fintype.ofFinite _
  let : Fintype {d : G.Dart // QuotientDartGeometry.keep P.quotient d} := Fintype.ofFinite _
  have removed : ¬ QuotientDartGeometry.keep P.quotient edge := by
    change ¬ P.quotient (P.point (.inl 0)) ≠ P.quotient (P.point (.inl 1))
    rw [P.quotient_inside (P.point_inside _),P.quotient_inside (P.point_inside _)]
    exact not_not_intro rfl
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_lt (x := edge) removed

end Data

variable {V : Type} {G : SimpleGraph V} (P : Data G)

private theorem fourth : ∀ a b c : Color, ∃ d : Color, d ≠ a ∧ d ≠ b ∧ d ≠ c :=
  by decide +kernel

theorem retained_proper (C : P.source.Coloring Color) {v w : V}
    (v_out : v ∉ P.active) (w_out : w ∉ P.active) (edge : G.Adj v w) :
    C (P.quotient v) ≠ C (P.quotient w) := by
  apply C.valid
  apply SimpleGraph.map_adj_apply' edge
  intro same
  rcases (SingleClusterQuotient.quotient_eq P.cluster).mp same with same | ⟨hv,hw⟩
  · exact edge.ne same
  · exact P.rigid_independent v hv v_out w hw w_out edge

theorem outside_value (C : P.source.Coloring Color) {v : V}
    (outside : v ∉ P.cluster) (attached : ∃ w ∈ P.cluster, G.Adj w v) :
    C (P.quotient v) ≠ C none := by
  obtain ⟨w,inside,edge⟩ := attached
  have distinct : P.quotient v ≠ P.quotient w := by
    rw [P.quotient_inside inside]
    exact fun same => outside ((SingleClusterQuotient.quotient_none P.cluster v).mp same)
  have proper := C.valid (SimpleGraph.map_adj_apply' edge.symm distinct)
  simpa only [P.quotient_inside inside] using proper

theorem repair_core (C : P.source.Coloring Color) :
    ∃ core : (JointOddWheelOccurrence.graph P.slot).Coloring Color,
      (∀ i, core i ≠ C none) ∧
      ∀ i v, G.Adj (P.point i) v → v ∉ P.active → core i ≠ C (P.quotient v) := by
  obtain ⟨anchor,v,tag⟩ := P.anchor
  obtain ⟨flex,used⟩ := P.used
  obtain ⟨choice,away,tip,apart⟩ := fourth (C none) (C (P.quotient P.tip))
    (C (P.quotient v))
  let blocked : Fin (P.n + 2) → Color := fun i =>
    (P.slot i).elim (fun w => C (P.quotient w)) (fun _ => choice)
  have nonzero (i) : blocked i ≠ C none := by
    cases observed : P.slot i with
    | inl w =>
      simpa only [blocked,observed,Sum.elim_inl] using
        outside_value P C (P.retained_outside i w observed)
          ⟨P.point (.inl i),P.point_inside _,P.retained_attached i w observed⟩
    | inr p => simpa only [blocked,observed,Sum.elim_inr] using away
  have different : ¬ ∀ i, blocked i = blocked 0 := by
    intro constant
    have equal := (constant flex).trans (constant anchor).symm
    have values : choice = C (P.quotient v) := by
      simpa only [blocked,used,tag,Sum.elim_inl,Sum.elim_inr] using equal
    exact apart values
  obtain ⟨cycle,avoids⟩ := CycleBoundaryRepair.nonconstant (C none) blocked nonzero different
  let value : Fin (P.n + 2) ⊕ Unit → Color := Sum.elim cycle (fun _ => choice)
  have flex_edge (i) (edge : P.slot i = .inr ()) : cycle i ≠ choice := by
    simpa only [blocked,edge,Sum.elim_inr] using (avoids i).2
  let core : (JointOddWheelOccurrence.graph P.slot).Coloring Color := .mk value (by
    rintro (i | p) (j | q) edge
    · exact cycle.valid edge
    · cases q; exact flex_edge i edge
    · cases p; exact (flex_edge j edge).symm
    · exact edge.elim)
  have coreAway (i) : core i ≠ C none := by
    rcases i with i | p
    · exact (avoids i).1
    · exact away
  refine ⟨core,coreAway,?_⟩
  rintro (i | p) w edge outside
  · rcases P.ring_ports i w edge outside with inside | ⟨z,observed,same⟩
    · rw [P.quotient_inside inside]
      exact coreAway _
    · subst w
      change cycle i ≠ C (P.quotient z)
      simpa only [blocked,observed,Sum.elim_inl] using (avoids i).2
  · cases p
    rcases P.flex_ports w edge outside with inside | same
    · rw [P.quotient_inside inside]
      exact coreAway _
    · subst w
      exact tip

theorem reconstruct (C : P.source.Coloring Color) :
    ∃ full : G.Coloring Color, ∀ v, v ∉ P.active → full v = C (P.quotient v) := by
  classical
  obtain ⟨core,_,ports⟩ := repair_core P C
  let value : V → Color := fun v =>
    if h : ∃ i, P.point i = v then core h.choose else C (P.quotient v)
  have active_value (i) : value (P.point i) = core i := by
    have h : ∃ j, P.point j = P.point i := ⟨i,rfl⟩
    simp only [value,dite_eq_left h]
    exact congrArg core (P.point.injective h.choose_spec)
  have kept_value (v) (outside : v ∉ P.active) : value v = C (P.quotient v) :=
    dite_eq_right outside
  have valid {v w} (edge : G.Adj v w) : value v ≠ value w := by
    by_cases hv : v ∈ P.active
    · obtain ⟨i,rfl⟩ := hv
      rw [active_value]
      by_cases hw : w ∈ P.active
      · obtain ⟨j,rfl⟩ := hw
        rw [active_value]
        exact core.valid (P.point.map_rel_iff.mp edge)
      · rw [kept_value w hw]
        exact ports i w edge hw
    · rw [kept_value v hv]
      by_cases hw : w ∈ P.active
      · obtain ⟨j,rfl⟩ := hw
        rw [active_value]
        exact (ports j v edge.symm hv).symm
      · rw [kept_value w hw]
        exact retained_proper P C hv hw edge
  exact ⟨.mk value (fun edge => valid edge),kept_value⟩

end
end FourColor.FlexibleWheel
