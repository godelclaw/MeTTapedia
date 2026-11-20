import MettapediaFourColor.CoherentThetaOccurrence

/-!
# Complete reconstruction through a theta with coupled ports

Every list and every exterior inequality comes from one complete quotient
colouring. The two paths and the shared spoke are repaired jointly; all
other vertices retain that same witness. No independent endpoint selection
or exterior recolouring assumption is used.
-/
namespace FourColor.CoherentThetaRepair
open SimpleGraph CoherentThetaOccurrence

noncomputable section

variable {V : Type*} {G : SimpleGraph V} {q : ℕ} (P : Data G q)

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

theorem fits_avoids {T : Type*} (outside : Fin 7 → T) (bottom : Fin (q + 1) → T)
    (field : CoherentThetaListRepair.Vertex q → T)
    (fit : CoherentThetaListRepair.Fits outside bottom field) :
    ∀ i v, Ports outside bottom i v → field i ≠ v := by
  rcases fit with ⟨h0,h1,hx,h3,h4,hp,hq,low⟩
  rintro (_ | (b | (i | i))) v slot
  · rcases slot with rfl | rfl
    · exact hp
    · exact hq
  · exact slot.elim
  · rcases slot with ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩ | ⟨rfl | rfl,rfl⟩
    · exact h0
    · exact h1
    · exact hx
    · exact h3
    · exact h4
  · subst v
    exact low i

theorem repair_core (C : P.source.Coloring Color) :
    ∃ core : (CoherentThetaListRepair.graph q).Coloring Color,
      (∀ i, core i ≠ C none) ∧
      ∀ i v, G.Adj (P.point i) v → v ∉ P.active → core i ≠ C (P.quotient v) := by
  let outside : Fin 7 → Color := fun i => C (P.quotient (P.outside i))
  let bottom : Fin (q + 1) → Color := fun i => C (P.quotient (P.bottom i))
  have outside_kept (i) : P.outside i ∉ P.active := by
    rintro ⟨j, same⟩
    exact P.outside_cluster i (same ▸ P.point_inside j)
  have bottom_kept (i) : P.bottom i ∉ P.active := by
    rintro ⟨j, same⟩
    exact P.bottom_cluster i (same ▸ P.point_inside j)
  have observed : CoherentThetaListRepair.Edges outside bottom :=
    ⟨retained_proper P C (outside_kept 0) (outside_kept 1) P.edges.1,
      retained_proper P C (outside_kept 2) (outside_kept 1) P.edges.2.1,
      retained_proper P C (outside_kept 3) (outside_kept 5) P.edges.2.2.1,
      retained_proper P C (outside_kept 5) (outside_kept 6) P.edges.2.2.2.1,
      retained_proper P C (outside_kept 5) (outside_kept 4) P.edges.2.2.2.2.1,
      retained_proper P C (outside_kept 6) (outside_kept 4) P.edges.2.2.2.2.2.1,
      retained_proper P C (bottom_kept _) (outside_kept 6) P.edges.2.2.2.2.2.2⟩
  obtain ⟨core,away,fit⟩ := CoherentThetaListRepair.repair (C none) outside bottom observed
    (fun i => outside_value P C (P.outside_cluster i) (P.outside_attached i))
    (fun i => outside_value P C (P.bottom_cluster i) (P.bottom_attached i))
  refine ⟨core,away,?_⟩
  intro i v edge kept
  rcases P.ports i v edge kept with inside | port
  · rw [P.quotient_inside inside]
    exact away _
  · rcases i with _ | (b | (i | i))
    · rcases port with rfl | rfl
      · exact fit.2.2.2.2.2.1
      · exact fit.2.2.2.2.2.2.1
    · exact port.elim
    · rcases port with ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩ | ⟨rfl | rfl,rfl⟩
      · exact fit.1
      · exact fit.2.1
      · exact fit.2.2.1
      · exact fit.2.2.2.1
      · exact fit.2.2.2.2.1
    · subst v
      exact fit.2.2.2.2.2.2.2 i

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
end FourColor.CoherentThetaRepair
