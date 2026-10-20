import MettapediaFourColor.JointWheelQuotient

/-!
# Simultaneous reconstruction from one complete colouring

Every supplied wheel uses the same actual joint quotient colouring.
Petal colours are chosen together from the corresponding even-cycle
lists; every other vertex retains that one colouring's value. Disjoint
supports prove that no unmodified port is a petal of another wheel.
No step pulls a batch colouring back to an unrepaired smaller wheel.
-/

namespace FourColor.JointWheelReconstruction

open SimpleGraph MatchedWheelOccurrence JointWheelQuotient

universe u v

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type u} {I : Type v} {G : SimpleGraph V}
  (P : I → Data G) (separated : Separated P)
  (C : (source P separated).Coloring Color)

theorem exists_cycle (i : I) :
    ∃ cycle : (cycleGraph ((P i).n + 2)).Coloring Color,
      ∀ j, cycle j ≠ C (quotient P separated (P i).hub) ∧
        cycle j ≠ C (quotient P separated ((P i).free j)) := by
  apply EvenWheelListRepair.repair _ (P i).even
  intro j
  have unequal : quotient P separated ((P i).free j) ≠
      quotient P separated ((P i).petal j) := by
    rw [quotient_petal]
    exact quotient_free_ne_hub P separated i j
  have edge := SimpleGraph.map_adj_apply' ((P i).free_adj j).symm unequal
  have proper := C.valid edge
  simpa only [quotient_petal] using proper

def cycle (i : I) : (cycleGraph ((P i).n + 2)).Coloring Color :=
  (exists_cycle P separated C i).choose

theorem cycle_avoids (i : I) (j : Fin ((P i).n + 2)) :
    cycle P separated C i j ≠ C (quotient P separated (P i).hub) ∧
      cycle P separated C i j ≠ C (quotient P separated ((P i).free j)) :=
  (exists_cycle P separated C i).choose_spec j

def value (x : V) : Color :=
  if found : ∃ index : PetalIndex P, petalVertex P index = x then
    cycle P separated C found.choose.1 found.choose.2
  else C (quotient P separated x)

theorem value_petal (i : I) (j : Fin ((P i).n + 2)) :
    value P separated C ((P i).petal j) = cycle P separated C i j := by
  classical
  have found : ∃ index : PetalIndex P, petalVertex P index = (P i).petal j :=
    ⟨⟨i, j⟩, rfl⟩
  have chosen : found.choose = ⟨i, j⟩ :=
    petalVertex_injective P separated found.choose_spec
  simp only [value, dite_eq_left found]
  exact congrArg (fun index : PetalIndex P =>
    cycle P separated C index.1 index.2) chosen

theorem value_unchanged (x : V) (not_petal : ∀ i j, x ≠ (P i).petal j) :
    value P separated C x = C (quotient P separated x) := by
  have not_found : ¬ ∃ index : PetalIndex P, petalVertex P index = x := by
    rintro ⟨⟨i, j⟩, same⟩
    exact not_petal i j same.symm
  simp only [value, dite_eq_right not_found]

theorem value_hub (i : I) :
    value P separated C (P i).hub = C (quotient P separated (P i).hub) := by
  apply value_unchanged
  exact not_other_petal P separated i
    ((P i).cluster_subset_support (P i).hub_mem_cluster) (P i).hub_ne_petal

theorem value_hat (i : I) {x : V} (hat : x ∈ (P i).hats) :
    value P separated C x = C (quotient P separated (P i).hub) := by
  rw [value_unchanged P separated C x (not_other_petal P separated i
    ((P i).cluster_subset_support ((P i).hat_mem_cluster hat))
    ((P i).hat_ne_petal x hat)), quotient_hat P separated i hat]

theorem value_free (i : I) (j : Fin ((P i).n + 2)) :
    value P separated C ((P i).free j) = C (quotient P separated ((P i).free j)) := by
  apply value_unchanged
  exact not_other_petal P separated i ((P i).free_mem_support j) ((P i).free_ne_petal j)

theorem petal_proper (i : I) (j : Fin ((P i).n + 2)) {x : V}
    (edge : G.Adj ((P i).petal j) x) :
    value P separated C ((P i).petal j) ≠ value P separated C x := by
  classical
  by_cases hub : x = (P i).hub
  · rw [hub, value_petal, value_hub]
    exact (cycle_avoids P separated C i j).1
  by_cases rim : ∃ k, x = (P i).petal k
  · obtain ⟨k, rfl⟩ := rim
    rw [value_petal, value_petal]
    exact (cycle P separated C i).valid (((P i).rim_adj j k).mp edge)
  rcases (P i).attachments j x edge hub (by simpa only [not_exists] using rim) with hat | rfl
  · rw [value_petal, value_hat P separated C i hat]
    exact (cycle_avoids P separated C i j).1
  · rw [value_petal, value_free]
    exact (cycle_avoids P separated C i j).2

theorem proper {x y : V} (edge : G.Adj x y) : value P separated C x ≠ value P separated C y := by
  classical
  by_cases first : ∃ index : PetalIndex P, petalVertex P index = x
  · obtain ⟨⟨i, j⟩, rfl⟩ := first
    exact petal_proper P separated C i j edge
  by_cases second : ∃ index : PetalIndex P, petalVertex P index = y
  · obtain ⟨⟨i, j⟩, rfl⟩ := second
    exact (petal_proper P separated C i j edge.symm).symm
  have not_first : ∀ i j, x ≠ (P i).petal j := by
    intro i j same
    exact first ⟨⟨i, j⟩, same.symm⟩
  have not_second : ∀ i j, y ≠ (P i).petal j := by
    intro i j same
    exact second ⟨⟨i, j⟩, same.symm⟩
  rw [value_unchanged P separated C x not_first, value_unchanged P separated C y not_second]
  apply C.valid
  apply SimpleGraph.map_adj_apply' edge
  intro same
  rcases (quotient_eq P separated).mp same with equal | ⟨i, hx, hy⟩
  · exact edge.ne equal
  · exact (P i).rigid_independent hx hy (not_first i) (not_second i) edge

def reconstruct : G.Coloring Color := SimpleGraph.Coloring.mk (value P separated C)
  (by intro x y edge; exact proper P separated C edge)

/-- Every non-petal vertex retains the same whole smaller-map witness,
including all hubs, hats and external free attachments. -/
theorem reconstruct_unchanged (x : V) (not_petal : ∀ i j, x ≠ (P i).petal j) :
    reconstruct P separated C x = C (quotient P separated x) :=
  value_unchanged P separated C x not_petal

theorem reconstruct_hub (i : I) :
    reconstruct P separated C (P i).hub = C (quotient P separated (P i).hub) :=
  value_hub P separated C i

end
end FourColor.JointWheelReconstruction
