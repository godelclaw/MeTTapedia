import MettapediaFourColor.PairedPathRepair
import MettapediaFourColor.JointOddWheelOccurrence

/-!
# Joint repair through a triangular terminal and an arbitrary paired rim

One terminal sees a retained tip and the shared auxiliary; the next sees
only that auxiliary outside the rigid cluster. Two adjacent exterior tips
force distinct colours in the complete quotient field. They supply the
terminal colours, while one fourth colour supplies the auxiliary. The
paired path theorem repairs every remaining pair jointly.
-/
namespace FourColor.PairedTerminalWheel
open SimpleGraph Color
noncomputable section

def slot (k : ℕ) (i : Fin (2 * k + 2)) : Unit ⊕ Unit :=
  if i.val < 2*k then .inl () else .inr ()

structure Data {V : Type} (G : SimpleGraph V) where
  pairs : ℕ
  port : Fin pairs → V
  point : JointOddWheelOccurrence.graph (slot pairs) ↪g G
  cluster : Set V
  point_inside : ∀ i, point i ∈ cluster
  connected : (G.induce cluster).Connected
  rigid_independent : ∀ v ∈ cluster, v ∉ Set.range point →
    ∀ w ∈ cluster, w ∉ Set.range point → ¬ G.Adj v w
  port_outside : ∀ j, port j ∉ cluster
  port_attached : ∀ j, G.Adj (point (.inl ⟨2*j.val,by omega⟩)) (port j)
  left : V
  right : V
  left_outside : left ∉ cluster
  right_outside : right ∉ cluster
  left_attached : G.Adj (point (.inl ⟨2*pairs,by omega⟩)) left
  right_attached : ∃ w ∈ cluster, G.Adj w right
  tips_adjacent : G.Adj left right
  ring_ports : ∀ i v, G.Adj (point (.inl i)) v → v ∉ Set.range point →
    v ∈ cluster ∨ (∃ j, i.val < 2*pairs ∧ i.val/2 = j.val ∧ v = port j) ∨
      (i.val = 2*pairs ∧ v = left)
  flex_ports : ∀ v, G.Adj (point (.inr ())) v → v ∉ Set.range point →
    v ∈ cluster ∨ v = left ∨ v = right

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
  have adjacent : (JointOddWheelOccurrence.graph (slot P.pairs)).Adj (.inl 0) (.inl 1) :=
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
    ∃ core : (JointOddWheelOccurrence.graph (slot P.pairs)).Coloring Color,
      (∀ i, core i ≠ C none) ∧
      ∀ i v, G.Adj (P.point i) v → v ∉ P.active → core i ≠ C (P.quotient v) := by
  have outsideActive (v : V) (outside : v ∉ P.cluster) : v ∉ P.active := by
    rintro ⟨i,rfl⟩
    exact outside (P.point_inside i)
  have leftAway := outside_value P C P.left_outside
    ⟨P.point (.inl ⟨2*P.pairs,by omega⟩),P.point_inside _,P.left_attached⟩
  have rightAway := outside_value P C P.right_outside P.right_attached
  have different := retained_proper P C (outsideActive P.left P.left_outside)
    (outsideActive P.right P.right_outside) P.tips_adjacent
  let port : ℕ → Color := fun i =>
    if bound : i < P.pairs then C (P.quotient (P.port ⟨i,bound⟩)) else C none
  have port_value (j : Fin P.pairs) : port j.val = C (P.quotient (P.port j)) := by
    simp only [port,dite_eq_left j.isLt]
  have nonzero (i) (bound : i < P.pairs) : port i ≠ C none := by
    rw [port_value ⟨i,bound⟩]
    exact outside_value P C (P.port_outside _)
      ⟨P.point (.inl ⟨2*i,by omega⟩),P.point_inside _,P.port_attached ⟨i,bound⟩⟩
  obtain ⟨cycle,away,avoids,atSix,atFive⟩ := PairedPathRepair.cycle
    (C none) P.pairs port nonzero (C (P.quotient P.left)) (C (P.quotient P.right))
    leftAway rightAway different
  obtain ⟨choice,ch,cl,cr⟩ := fourth (C none)
    (C (P.quotient P.left)) (C (P.quotient P.right))
  have terminal (i : Fin (2*P.pairs+2)) (marked : slot P.pairs i = .inr ()) :
      cycle i ≠ choice := by
    have large : 2*P.pairs ≤ i.val := by
      by_contra! small
      simp only [slot,ite_eq_left small,Sum.inl_ne_inr] at marked
    have cases : i.val = 2*P.pairs ∨ i.val = 2*P.pairs+1 := by omega
    rcases cases with six | five
    · have same : i = ⟨2*P.pairs,by omega⟩ := Fin.ext six
      rw [same,atSix]
      exact cr.symm
    · have same : i = ⟨2*P.pairs+1,by omega⟩ := Fin.ext five
      rw [same,atFive]
      exact cl.symm
  let core : (JointOddWheelOccurrence.graph (slot P.pairs)).Coloring Color :=
    .mk (Sum.elim cycle (fun _ => choice)) (by
      rintro (i | p) (j | q) edge
      · exact cycle.valid edge
      · cases q; exact terminal i edge
      · cases p; exact (terminal j edge).symm
      · exact edge.elim)
  have coreAway (i) : core i ≠ C none := by
    rcases i with i | p
    · exact away i
    · exact ch
  refine ⟨core,coreAway,?_⟩
  rintro (i | p) v edge outside
  · rcases P.ring_ports i v edge outside with inside | ⟨j,ordinary,index,rfl⟩ | ⟨six,rfl⟩
    · rw [P.quotient_inside inside]
      exact coreAway _
    · change cycle i ≠ C (P.quotient (P.port j))
      simpa only [index,port_value] using avoids i ordinary
    · have same : i = ⟨2*P.pairs,by omega⟩ := Fin.ext six
      change cycle i ≠ C (P.quotient P.left)
      rw [same,atSix]
      exact different.symm
  · cases p
    rcases P.flex_ports v edge outside with inside | rfl | rfl
    · rw [P.quotient_inside inside]
      exact coreAway _
    · exact cl
    · exact cr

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
end FourColor.PairedTerminalWheel
