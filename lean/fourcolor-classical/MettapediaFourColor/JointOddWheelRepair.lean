import MettapediaFourColor.JointOddWheelOccurrence

/-!
# Whole colouring reconstruction through coupled odd boundary cycles

One actual quotient colouring supplies every observed colour and every
auxiliary list. The odd comparison cycle guarantees a compatible choice,
then the inner ring repairs jointly. Every vertex outside the active ring
and its auxiliary spokes retains the same complete quotient witness.
Planarity, recursive admission and geometric supply remain separate.
-/
namespace FourColor.JointOddWheelRepair
open SimpleGraph JointOddWheelOccurrence

noncomputable section

variable {V : Type*} {G : SimpleGraph V} (P : Data G)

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
    ∃ core : (graph P.slot).Coloring Color,
      (∀ i, core i ≠ C none) ∧
      ∀ i v, G.Adj (P.point i) v → v ∉ P.active → core i ≠ C (P.quotient v) := by
  let slot : Fin (P.n + 2) → Color ⊕ P.Aux :=
    fun i => (P.slot i).map (fun v => C (P.quotient v)) id
  let boundary : Fin (P.m + 2) → Color := fun i => C (P.quotient (P.boundary i))
  have nonzero (i) : boundary i ≠ C none :=
    outside_value P C (P.boundary_outside i) (P.boundary_attached i)
  have retained (i b) (tag : slot i = .inl b) : b ≠ C none := by
    cases original : P.slot i with
    | inl v =>
      have same : C (P.quotient v) = b := by simpa only [slot, original, Sum.map_inl,
        Sum.inl.injEq] using tag
      exact same ▸ outside_value P C (P.retained_outside i v original)
        ⟨P.point (.inl i), P.point_inside _, P.retained_attached i v original⟩
    | inr p => simp only [slot, original, Sum.map_inr, id_eq, Sum.inr_ne_inl] at tag
  have anchor : ∃ i b, slot i = .inl b := by
    obtain ⟨i, v, tag⟩ := P.anchor
    exact ⟨i, C (P.quotient v), by simp only [slot, tag, Sum.map_inl]⟩
  have used (p) : ∃ i, slot i = .inr p := by
    obtain ⟨i, tag⟩ := P.used p
    exact ⟨i, by simp only [slot, tag, Sum.map_inr, id_eq]⟩
  have boundary_kept (i) : P.boundary i ∉ P.active := by
    rintro ⟨j, same⟩
    exact P.boundary_outside i (same ▸ P.point_inside j)
  have link (i) : boundary i ≠ boundary (i + 1) ∨
      ∃ p, P.left p = i ∧ P.right p = i + 1 := by
    rcases P.link i with edge | gap
    · exact Or.inl (retained_proper P C (boundary_kept i) (boundary_kept _) edge)
    · exact Or.inr gap
  have cover (i) : (∃ k b, slot k = .inl b ∧ boundary i ≠ b) ∨
      ∃ p, P.left p = i ∨ P.right p = i := by
    rcases P.cover i with ⟨k, v, tag, edge⟩ | gap
    · have kept : v ∉ P.active := by
        rintro ⟨j, same⟩
        exact P.retained_outside k v tag (same ▸ P.point_inside j)
      exact Or.inl ⟨k, C (P.quotient v), by simp only [slot, tag, Sum.map_inl],
        retained_proper P C (boundary_kept i) kept edge⟩
    · exact Or.inr gap
  obtain ⟨choice, allowed, cycle, avoids⟩ := JointOddBoundaryChoice.reconstruct
    (C none) slot boundary P.left P.right P.odd nonzero retained anchor used link cover
  let value : Fin (P.n + 2) ⊕ P.Aux → Color := Sum.elim cycle choice
  have ring_aux (i p) (tag : P.slot i = .inr p) : cycle i ≠ choice p := by
    simpa only [JointOddBoundaryChoice.observe, slot, tag, Sum.map_inr,
      id_eq, Sum.elim_inr] using (avoids i).2
  let core : (graph P.slot).Coloring Color := .mk value (by
    rintro (i | p) (j | q) edge
    · exact cycle.valid edge
    · exact ring_aux i q edge
    · exact (ring_aux j p edge).symm
    · exact edge.elim)
  have away (i) : core i ≠ C none := by
    rcases i with i | p
    · exact (avoids i).1
    · exact (allowed p).1
  refine ⟨core, away, ?_⟩
  rintro (i | p) v edge outside
  · rcases P.ring_ports i v edge outside with inside | ⟨w, tag, same⟩
    · rw [P.quotient_inside inside]
      exact away _
    · subst v
      change cycle i ≠ C (P.quotient w)
      simpa only [JointOddBoundaryChoice.observe, slot, tag, Sum.map_inl, Sum.elim_inl, id_eq]
        using (avoids i).2
  · rcases P.aux_ports p v edge outside with inside | same | same
    · rw [P.quotient_inside inside]
      exact away _
    · subst v
      exact (allowed p).2.1
    · subst v
      exact (allowed p).2.2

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
end FourColor.JointOddWheelRepair
