import MettapediaFourColor.LocalPortBarrierHex

/-!
# Eight exits suffice

The marked pair has no exits from the patch. Each of the four other
rim vertices has at most one. The two remaining vertices have at
most two each. Additional edges between the eight can only help.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)

include g in
theorem Hex.budget (h : Hex K w) : cost K (patch K w) ≤ 8 := by
  let W := patch K w
  let R := Finset.univ.image w
  let n := fun i => (K.neighborFinset i \ W).card
  have sub : R ⊆ W := by
    intro i p
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp p
    exact h.rim j
  have here (j : Fin 6) : w j ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have incl : ends w ⊆ R := by
    intro i p
    rcases mem_ends.mp p with rfl|rfl <;> exact here _
  have rimCount : R.card = 6 := by
    unfold R
    rw [Finset.card_image_of_injective _ w.injective,Finset.card_univ,Fintype.card_fin]
  have rim : ∑ i ∈ R \ ends w, n i ≤ 4 := by
    have atMost {i : V} {j k : Fin 6} (a : K.Adj i (w j)) (b : K.Adj i (w k)) (e : j ≠ k) :
        n i ≤ 1 := by
      have u : ({w j,w k} : Finset V) ⊆ K.neighborFinset i ∩ W := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_inter,
          mem_neighborFinset]
        exact ⟨⟨a,h.rim j⟩,b,h.rim k⟩
      have t := Finset.card_le_card u
      rw [Finset.card_pair (neq w e)] at t
      have f := Finset.card_sdiff_add_card_inter (K.neighborFinset i) W
      rw [degree g] at f
      unfold n
      omega
    have m (i : V) (p : i ∈ R \ ends w) : n i ≤ 1 := by
      obtain ⟨r,no⟩ := Finset.mem_sdiff.mp p
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp r
      fin_cases j
      · exact (no (mem_ends.mpr (.inl rfl))).elim
      · exact atMost h.xa.symm h.ab (by decide)
      · exact atMost h.ab.symm h.bc (by decide)
      · exact atMost h.bc.symm h.cd (by decide)
      · exact atMost h.cd.symm h.dy (by decide)
      · exact (no (mem_ends.mpr (.inr rfl))).elim
    apply (Finset.sum_le_sum m).trans
    rw [Finset.sum_const,Finset.card_sdiff_of_subset incl,rimCount,ends,
      Finset.card_pair h.yx.ne.symm]
    decide
  have extra : ∑ i ∈ W \ R, n i ≤ 4 := by
    have m (i : V) (p : i ∈ W \ R) : n i ≤ 2 := by
      obtain ⟨r,no⟩ := Finset.mem_sdiff.mp p
      have hit : (K.neighborFinset i ∩ W).Nonempty := by
        rcases mem_patch.mp r with rfl | rfl | a
        · exact (no (here _)).elim
        · exact (no (here _)).elim
        rcases mem_near.mp a with a|a
        · exact ⟨_,Finset.mem_inter.mpr ⟨(K.mem_neighborFinset _ _).mpr a.symm,h.rim _⟩⟩
        · exact ⟨_,Finset.mem_inter.mpr ⟨(K.mem_neighborFinset _ _).mpr a.symm,h.rim _⟩⟩
      have t := Finset.card_pos.mpr hit
      have f := Finset.card_sdiff_add_card_inter (K.neighborFinset i) W
      rw [degree g] at f
      unfold n
      omega
    apply (Finset.sum_le_sum m).trans
    have size : W.card = 8 := h.eight g
    rw [Finset.sum_const,Finset.card_sdiff_of_subset sub,rimCount,size]
    decide
  have none : ∑ i ∈ ends w, n i = 0 := by
    apply Finset.sum_eq_zero
    intro i p
    apply Finset.card_eq_zero.mpr
    apply Finset.sdiff_eq_empty_iff_subset.mpr
    intro j e
    by_contra t
    exact h.shield.2 p (Finset.mem_compl.mpr t) ((K.mem_neighborFinset _ _).mp e)
  rw [sum_exits]
  change ∑ i ∈ W, n i ≤ 8
  rw [← Finset.sum_sdiff sub,← Finset.sum_sdiff incl,none]
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
