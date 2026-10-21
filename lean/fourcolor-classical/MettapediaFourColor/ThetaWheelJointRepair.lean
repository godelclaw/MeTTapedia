import MettapediaFourColor.ThetaWheelOccurrence

/-!
# Complete witness reconstruction for a coupled-rim contraction

Every list is obtained from the same proper colouring of the literal
quotient. The theta reconstruction colours both paths and their shared
junctions together. All vertices outside the active graph retain that
whole witness, including the contracted rigid vertices.
-/

namespace FourColor.ThetaWheelJointRepair

open SimpleGraph ThetaWheelOccurrence

noncomputable section

variable {V : Type*} {G : SimpleGraph V} (P : Data G)

theorem retained_proper (C : P.source.Coloring Color) {v w : V}
    (v_out : v ∉ P.active) (w_out : w ∉ P.active) (edge : G.Adj v w) :
    C (P.quotient v) ≠ C (P.quotient w) := by
  apply C.valid
  apply SimpleGraph.map_adj_apply' edge
  intro same
  rcases (SingleClusterQuotient.quotient_eq P.cluster).mp same with same | ⟨hv,hw⟩
  · exact edge.ne same
  · exact P.rigid_independent v hv v_out w hw w_out edge

theorem repair_core (C : P.source.Coloring Color) :
    ∃ core : (ThetaWheelListRepair.graph P.p P.q).Coloring Color,
      (∀ i, core i ≠ C none) ∧
      ∀ i v, G.Adj (P.petal i) v → v ∉ P.active → core i ≠ C (P.quotient v) := by
  let upper := fun i => C (P.quotient (P.upper_free i))
  let lower := fun i => C (P.quotient (P.lower_free i))
  have nonzero (i) : upper i ≠ C none := by
    apply C.valid
    change (G.map P.quotient).Adj (P.quotient (P.upper_free i)) none
    have edge := SimpleGraph.map_adj_apply' (P.upper_free_adj i).symm
      (show P.quotient (P.upper_free i) ≠ P.quotient (P.petal (.inr (.inl i))) by
        rw [P.quotient_active]
        exact fun same => P.upper_free_outside i
          ((SingleClusterQuotient.quotient_none P.cluster _).mp same))
    simpa only [P.quotient_active] using edge
  obtain ⟨core,avoids,up,down⟩ := ThetaWheelListRepair.repair (C none) upper lower nonzero
  refine ⟨core,avoids,?_⟩
  rintro (b | (i | i)) v edge outside
  · rw [P.quotient_inside (P.junction_ports b v edge outside)]
    exact avoids _
  · rcases P.upper_ports i v edge outside with inside | rfl
    · rw [P.quotient_inside inside]
      exact avoids _
    · exact up i
  · rcases P.lower_ports i v edge outside with inside | rfl
    · rw [P.quotient_inside inside]
      exact avoids _
    · exact down i

/-- Both touching rims consume one actual smaller colouring. No exterior
vertex or shared junction is chosen independently by another repair. -/
theorem reconstruct (C : P.source.Coloring Color) :
    ∃ full : G.Coloring Color,
      ∀ v, v ∉ P.active → full v = C (P.quotient v) := by
  classical
  obtain ⟨core,_avoids,ports⟩ := repair_core P C
  let value : V → Color := fun v =>
    if h : ∃ i, P.petal i = v then core h.choose else C (P.quotient v)
  have active_value (i : P.Index) : value (P.petal i) = core i := by
    have h : ∃ j, P.petal j = P.petal i := ⟨i,rfl⟩
    simp only [value,dite_eq_left h]
    exact congrArg core (P.petal.injective h.choose_spec)
  have outside_value (v : V) (outside : v ∉ P.active) :
      value v = C (P.quotient v) := by
    exact dite_eq_right outside
  have valid {v w : V} (edge : G.Adj v w) : value v ≠ value w := by
    by_cases hv : v ∈ P.active
    · obtain ⟨i,rfl⟩ := hv
      rw [active_value]
      by_cases hw : w ∈ P.active
      · obtain ⟨j,rfl⟩ := hw
        rw [active_value]
        exact core.valid (P.petal.map_rel_iff.mp edge)
      · rw [outside_value w hw]
        exact ports i w edge hw
    · rw [outside_value v hv]
      by_cases hw : w ∈ P.active
      · obtain ⟨j,rfl⟩ := hw
        rw [active_value]
        exact (ports j v edge.symm hv).symm
      · rw [outside_value w hw]
        exact retained_proper P C hv hw edge
  exact ⟨.mk value (fun edge => valid edge),outside_value⟩

end
end FourColor.ThetaWheelJointRepair
