import MettapediaFourColor.JointPendantOccurrence

/-!
# Complete shared reconstruction through a cycle and its attached paths

The same whole quotient field supplies both shared ports and every other
path list. The joint root choice and the cycle repair reconstruct all
active vertices. Every remaining vertex retains its complete witness.
-/
namespace FourColor.JointPendantRepair
open SimpleGraph JointPendantOccurrence

noncomputable section

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {other : Fin n → ℕ} (P : Data G other)

theorem retained_proper (C : P.source.Coloring Color) {v w : V}
    (v_out : v ∉ P.active) (w_out : w ∉ P.active) (edge : G.Adj v w) :
    C (P.quotient v) ≠ C (P.quotient w) := by
  apply C.valid
  apply SimpleGraph.map_adj_apply' edge
  intro same
  rcases (SingleClusterQuotient.quotient_eq P.cluster).mp same with same | ⟨hv, hw⟩
  · exact edge.ne same
  · exact P.rigid_independent v hv v_out w hw w_out edge

theorem outside_value (C : P.source.Coloring Color) {v : V}
    (outside : v ∉ P.cluster) (attached : ∃ w ∈ P.cluster, G.Adj w v) :
    C (P.quotient v) ≠ C none := by
  obtain ⟨w, inside, edge⟩ := attached
  have distinct : P.quotient v ≠ P.quotient w := by
    rw [P.quotient_inside inside]
    exact fun same => outside ((SingleClusterQuotient.quotient_none P.cluster v).mp same)
  have proper := C.valid (SimpleGraph.map_adj_apply' edge.symm distinct)
  simpa only [P.quotient_inside inside] using proper

theorem repair_core (C : P.source.Coloring Color) :
    ∃ core : (JointPendantCycleRepair.graph other).Coloring Color,
      (∀ i, core i ≠ C none) ∧
      ∀ i v, G.Adj (P.point i) v → v ∉ P.active → core i ≠ C (P.quotient v) := by
  let blocked (i) (j) := C (P.quotient (P.blocked i j))
  let left (i) := C (P.quotient (P.left i))
  let right (i) := C (P.quotient (P.right i))
  have first_same : blocked 0 0 = left 0 := congrArg (fun v => C (P.quotient v)) P.first_same
  have shared : right 0 = left 1 := congrArg (fun v => C (P.quotient v)) P.shared
  have left_ne (i) : left i ≠ C none := outside_value P C (P.left_outside i)
    ⟨P.point (.inr ⟨i,Fin.last _⟩),P.point_inside _,P.left_adj i⟩
  have right_ne (i) : right i ≠ C none := outside_value P C (P.right_outside i)
    ⟨P.point (.inr ⟨i,Fin.last _⟩),P.point_inside _,P.right_adj i⟩
  obtain ⟨core,away,fits⟩ := JointPendantCycleRepair.repair other (C none) blocked left right
    first_same shared left_ne right_ne
  refine ⟨core,away,?_⟩
  rintro (i | ⟨i,j⟩) v edge kept
  · rw [P.quotient_inside (P.ring_ports i v edge kept)]
    exact away _
  · by_cases internal : j.val < JointPendantCycleRepair.length other i
    · let k : Fin (JointPendantCycleRepair.length other i) := ⟨j.val,internal⟩
      have same : k.castSucc = j := Fin.ext rfl
      have edge' : G.Adj (P.point (.inr ⟨i,k.castSucc⟩)) v := by simpa only [same] using edge
      rcases P.internal_ports i k v edge' kept with inside | rfl
      · rw [P.quotient_inside inside]
        exact away _
      · have avoids := (fits i).2.1 k
        simpa only [same] using avoids
    · have same : j = Fin.last (JointPendantCycleRepair.length other i) :=
        Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      subst j
      rcases P.leaf_ports i v edge kept with inside | rfl | rfl
      · rw [P.quotient_inside inside]
        exact away _
      · exact (fits i).2.2.1
      · exact (fits i).2.2.2.1

theorem reconstruct (C : P.source.Coloring Color) :
    ∃ full : G.Coloring Color,
      ∀ v, v ∉ P.active → full v = C (P.quotient v) := by
  classical
  obtain ⟨core, _away, ports⟩ := repair_core P C
  let value : V → Color := fun v =>
    if h : ∃ i, P.point i = v then core h.choose else C (P.quotient v)
  have active_value (i) : value (P.point i) = core i := by
    have h : ∃ j, P.point j = P.point i := ⟨i, rfl⟩
    simp only [value, dite_eq_left h]
    exact congrArg core (P.point.injective h.choose_spec)
  have kept_value (v) (outside : v ∉ P.active) : value v = C (P.quotient v) :=
    dite_eq_right outside
  have valid {v w} (edge : G.Adj v w) : value v ≠ value w := by
    by_cases hv : v ∈ P.active
    · obtain ⟨i, rfl⟩ := hv
      rw [active_value]
      by_cases hw : w ∈ P.active
      · obtain ⟨j, rfl⟩ := hw
        rw [active_value]
        exact core.valid (P.point.map_rel_iff.mp edge)
      · rw [kept_value w hw]
        exact ports i w edge hw
    · rw [kept_value v hv]
      by_cases hw : w ∈ P.active
      · obtain ⟨j, rfl⟩ := hw
        rw [active_value]
        exact (ports j v edge.symm hv).symm
      · rw [kept_value w hw]
        exact retained_proper P C hv hw edge
  exact ⟨.mk value (fun edge => valid edge), kept_value⟩

end
end FourColor.JointPendantRepair
