import MettapediaFourColor.LocalPortJunctionWide

/-!
# Five active positions on an eight

There are at most two active positions per run. Five require
three nonempty gaps and use all five remaining positions. Thus
the runs have lengths two, two and one. For nine or ten units,
at least one of the two gaps beside the singleton must be a seven.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Octagon

def positions (b : Fin 8 → Bool) : ℕ :=
  ∑ i : Fin 8, 2 * active (b (i - 1)) (b i) (b (i + 1))

def Pairs (b : Fin 8 → Bool) : Prop :=
  b 0 = true ∧ b 1 = true ∧ b 2 = false ∧ b 3 = true ∧
  b 4 = true ∧ b 5 = false ∧ b 6 = true ∧ b 7 = false

instance (b : Fin 8 → Bool) : Decidable (Pairs b) := by unfold Pairs; infer_instance

theorem runs (b : Fin 8 → Bool) (many : 8 < positions b) :
    ∃ j, Pairs (fun i => b (i + j)) := by
  have check : ∀ a b c d e f g h : Bool, 8 < positions ![a, b, c, d, e, f, g, h] →
      ∃ j, Pairs (fun i => (![a, b, c, d, e, f, g, h] : Fin 8 → Bool) (i + j)) := by
    decide +kernel
  have eq : ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] = b := by
    funext i; fin_cases i <;> rfl
  have t := check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
  rw [eq] at t
  exact t many

theorem sum8 (w : Fin 8 → ℕ) :
    ∑ i, w i = w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + w 7)))))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  rfl

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {h : W} (dh : G.degree h = 8)
include geo dh

theorem pairs {r : Fin 8 → W} (row : RimAt R h r) (b : Pairs (five G ∘ r))
    (many : 8 < ∑ i, wide R h (r i)) : Found R h ∨ Found (reflect R) h := by
  obtain ⟨_, b1, b2, b3, _, b5, _, b7⟩ := b
  simp only [Function.comp_apply] at b1 b2 b3 b5 b7
  rw [sum8, inactive R h b2, inactive R h b5, inactive R h b7] at many
  have a := upper R h (r 0)
  have f := upper R h (r 1)
  have g := upper R h (r 3)
  have d := upper R h (r 4)
  have e := upper R h (r 6)
  obtain ⟨p, l⟩ := wide_flank geo (p := r 0) (row.order 7) (row.order 0) (.inr b1) (by omega)
  obtain ⟨v, t⟩ := wide_flank geo (p := r 4) (row.order 3) (row.order 4) (.inl b3) (by omega)
  have mid := wide_middle geo (p := r 6) (row.order 5) (row.order 6) b5 b7 (by omega)
  simp only [five, decide_eq_true_eq, decide_eq_false_iff_not] at b1 b2 b3
  apply either geo dh row mid b2 _ (.inl p) (.inr v)
  have must : 2 ≤ wide R h (r 0) ∨ 2 ≤ wide R h (r 4) := by omega
  rcases must with x | x
  · have eq : G.degree (r 7) = 7 ∨ G.degree (r 1) = 7 := l x
    omega
  have eq : G.degree (r 3) = 7 ∨ G.degree (r 5) = 7 := t x
  omega

theorem overload (large : 8 < ∑ p ∈ G.neighborFinset h, wide R h p) :
    Found R h ∨ Found (reflect R) h := by
  obtain ⟨a, edge⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, row, _⟩ := RimAt.around geo dh edge
  have bound : 8 < positions (five G ∘ r) := by
    rw [around row] at large
    refine large.trans_le (Finset.sum_le_sum fun i _ => ?_)
    have left := row.order (i - 1)
    rw [sub_add_cancel] at left
    exact bounded geo left (row.order i)
  obtain ⟨j, hit⟩ := runs _ bound
  rw [around (row.add j)] at large
  exact pairs geo dh (row.add j) hit large

end Octagon
end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
