import MettapediaFourColor.LocalPortJunctionArms

/-!
# An eight can refuse an isolated five

Nine units force five active positions. If the singleton sends
two, use its two tips. Otherwise all four ends send two. Their
arms either allow the refusal or supply the required repair.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction.Octagon
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {h : W} (dh : G.degree h = 8)
include geo dh

set_option maxHeartbeats 800000 in
-- Count the four end payments while retaining both oriented arms.
theorem five_payments {r : Fin 8 → W} (row : RimAt R h r) (b : Pairs (five G ∘ r))
    (many : 8 < ∑ i, above R h (r i)) : Found R h ∨ Found (reflect R) h := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
  simp only [Function.comp_apply] at b0 b1 b2 b3 b4 b5 b6 b7
  rw [sum8, above_zero R h b2, above_zero R h b5, above_zero R h b7] at many
  have a := above_le R h (r 0)
  have f := above_le R h (r 1)
  have g := above_le R h (r 3)
  have d := above_le R h (r 4)
  have e := above_le R h (r 6)
  have d1 : G.degree (r 1) = 5 := by simpa [five] using b1
  have d2 : G.degree (r 2) ≠ 5 := by simpa [five] using b2
  have d3 : G.degree (r 3) = 5 := by simpa [five] using b3
  have zero (u : 2 ≤ above R h (r 0)) :
      Flank R h (r 0) ∧ G.degree (r 7) = 7 := by
    have pay := (above_two u).2
    obtain ⟨v, t⟩ :=
      wide_flank geo (p := r 0) (row.order 7) (row.order 0) (.inr b1) (by omega)
    exact ⟨v, (t pay).resolve_right (show G.degree (r 1) ≠ 7 by omega)⟩
  have four (u : 2 ≤ above R h (r 4)) :
      Flank R h (r 4) ∧ G.degree (r 5) = 7 := by
    have pay := (above_two u).2
    obtain ⟨v, t⟩ :=
      wide_flank geo (p := r 4) (row.order 3) (row.order 4) (.inl b3) (by omega)
    exact ⟨v, (t pay).resolve_left (show G.degree (r 3) ≠ 7 by omega)⟩
  by_cases large : 2 ≤ above R h (r 6)
  · have paid := (above_two large).2
    have mid := wide_middle geo (p := r 6) (row.order 5) (row.order 6) b5 b7 (by omega)
    apply either geo dh row mid d2
    · by_cases q : 2 ≤ above R h (r 4)
      · exact Or.inl (four q).2
      exact Or.inr (zero (by omega)).2
    · by_cases q : 2 ≤ above R h (r 0)
      · exact Or.inl (zero q).1
      have u := (above_two (R := R) (h := h) (p := r 1) (by omega)).2
      exact .inr (wide_flank geo (p := r 1) (row.order 0) (row.order 1) (.inl b0) (by omega)).1
    by_cases q : 2 ≤ above R h (r 4)
    · exact Or.inr (four q).1
    have u := (above_two (R := R) (h := h) (p := r 3) (by omega)).2
    exact .inl (wide_flank geo (p := r 3) (row.order 2) (row.order 3) (.inr b4) (by omega)).1
  have q : 2 ≤ above R h (r 0) := by omega
  have v : 2 ≤ above R h (r 4) := by omega
  apply one_tip geo dh row d2 (four v).2 (zero q).2 (by simpa [five] using b6)
    (zero q).1 (four v).1 (by omega)
  · exact arm_left geo (above_two v).1 d3 (row.order 3) (row.order 4)
  exact arm_right geo (above_two q).1 d1 (row.order 7) (row.order 0)

theorem eight_cap (off : ¬ (Found R h ∨ Found (reflect R) h)) :
    ∑ p ∈ G.neighborFinset h, above R h p ≤ 8 := by
  obtain ⟨a, edge⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, row, _⟩ := RimAt.around geo dh edge
  by_contra! large
  have bound : 8 < positions (five G ∘ r) := by
    rw [around row] at large
    refine large.trans_le (Finset.sum_le_sum fun i _ => ?_)
    have left := row.order (i - 1)
    rw [sub_add_cancel] at left
    exact above_bounded geo left (row.order i)
  obtain ⟨j, hit⟩ := runs _ bound
  rw [around (row.add j)] at large
  exact off (five_payments geo dh (row.add j) hit large)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction.Octagon
