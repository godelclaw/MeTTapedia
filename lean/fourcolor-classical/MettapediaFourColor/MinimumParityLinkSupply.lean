import MettapediaFourColor.MinimumParityEdges

/-!
# Degree-five/six links prevent branching in a minimum parity selection

Selected neighbours in a cyclic link cannot be consecutive: the edge
between them would complete a triangle with two selected spokes. A
uniform shift-counting argument bounds their number by half the link.
Combining that bound with parity gives one selected edge at every
degree-five vertex and zero or two at every degree-six vertex.
-/

namespace FourColor.MinimumParityEdges

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  {S : Finset (Sym2 V)} (minimum : IsMinimum G S)
  (v : V) {n : ℕ} [NeZero n]
  (link : Fin n ≃ G.neighborSet v)

def selectedLink : Finset (Fin n) :=
  Finset.univ.filter (fun i => s(v, (link i).val) ∈ S)

include minimum

theorem selectedLink_card : (selectedLink G v link (S := S)).card = (incidence S v).card := by
  have injective : Function.Injective (fun i : Fin n => s(v, (link i).val)) := by
    intro i j same
    apply link.injective
    apply Subtype.ext
    simpa [(link j).property.ne] using same
  have image : (selectedLink G v link (S := S)).image (fun i => s(v, (link i).val)) =
      incidence S v := by
    ext e
    constructor
    · intro he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, by simp⟩
    · intro he
      obtain ⟨hs, hv⟩ := Finset.mem_filter.mp he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      have adjacent : G.Adj v w := by simpa using minimum.1 hs
      let x : G.neighborSet v := ⟨w, adjacent⟩
      refine Finset.mem_image.mpr ⟨link.symm x, ?_, ?_⟩
      · simp [selectedLink, x, hs]
      · simp [x]
  rw [← image, Finset.card_image_of_injective _ injective]

theorem selectedLink_bound
    (consecutive : ∀ i : Fin n, G.Adj (link i).val (link (i + 1)).val) :
    2 * (incidence S v).card ≤ n := by
  let selected := selectedLink G v link (S := S)
  have shift_inj : Function.Injective (fun i : Fin n => i + 1) := fun _ _ h => add_right_cancel h
  have disjoint : Disjoint selected (selected.image (fun i => i + 1)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨j, selectedJmem, rfl⟩ := Finset.mem_image.mp hj
    have selectedJ : s(v, (link j).val) ∈ S := (Finset.mem_filter.mp selectedJmem).2
    have selectedNext : s(v, (link (j + 1)).val) ∈ S := (Finset.mem_filter.mp hi).2
    exact no_selected_triangle_pair G minimum selectedJ selectedNext (consecutive j)
  have count : (selected ∪ selected.image (fun i => i + 1)).card ≤ n := by
    simpa using (Finset.card_le_univ (selected ∪ selected.image (fun i => i + 1)))
  rw [Finset.card_union_of_disjoint disjoint, Finset.card_image_of_injective _ shift_inj] at count
  have selected_count := selectedLink_card G minimum v link
  change selected.card = (incidence S v).card at selected_count
  omega

omit minimum in
theorem incidence_original_degree : (incidence G.edgeFinset v).card = G.degree v := by
  rw [incidence, ← G.incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree]

theorem degree_five_one (five : G.degree v = 5)
    (link : Fin 5 ≃ G.neighborSet v)
    (consecutive : ∀ i : Fin 5, G.Adj (link i).val (link (i + 1)).val) :
    (incidence S v).card = 1 := by
  have bound := selectedLink_bound G minimum v link consecutive
  have parity := minimum.2.1 v
  rw [incidence_original_degree, five] at parity
  omega

theorem degree_six_zero_or_two (six : G.degree v = 6)
    (link : Fin 6 ≃ G.neighborSet v)
    (consecutive : ∀ i : Fin 6, G.Adj (link i).val (link (i + 1)).val) :
    (incidence S v).card = 0 ∨ (incidence S v).card = 2 := by
  have bound := selectedLink_bound G minimum v link consecutive
  have parity := minimum.2.1 v
  rw [incidence_original_degree, six] at parity
  omega

end
end FourColor.MinimumParityEdges
