import Mettapedia.Combinatorics.WitnessRigidity.ColourCutBalanced
import Mettapedia.Combinatorics.WitnessRigidity.ColourCutPivots
import Mettapedia.Combinatorics.WitnessRigidity.ColourCutRelations

/-!
# The minimum maximum prefix rank of the Heawood colouring relation

The best value is 96 in characteristic two, 99 in characteristic
three, 102 in characteristic five, and 105 otherwise. The same
vertex order attains these minima in every field.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Heawood
open Finset Middle
open scoped Classical

variable (K : Type*) [Field K]

noncomputable def target :=
  if (2 : K) = 0 then 96 else if (3 : K) = 0 then 99 else if (5 : K) = 0 then 102 else 105

theorem limits : 96 ≤ target K ∧ target K ≤ 105 := by
  unfold target
  split_ifs <;> decide

theorem vanishes (i : ℕ) : (factor i : K) = 0 ↔ target K ≤ i := by
  have e6 : (6 : K) = 0 ↔ (2 : K) = 0 ∨ (3 : K) = 0 := by
    rw [show (6 : K) = 2*3 by ring, mul_eq_zero]
  have e120 : (120 : K) = 0 ↔ (2 : K) = 0 ∨ (3 : K) = 0 ∨ (5 : K) = 0 := by
    rw [show (120 : K) = 2*2*2*3*5 by ring]
    simp [mul_eq_zero, or_assoc]
  have e360 : (360 : K) = 0 ↔ (2 : K) = 0 ∨ (3 : K) = 0 ∨ (5 : K) = 0 := by
    rw [show (360 : K) = 120*3 by ring, mul_eq_zero, e120]
    tauto
  have e1080 : (1080 : K) = 0 ↔ (2 : K) = 0 ∨ (3 : K) = 0 ∨ (5 : K) = 0 := by
    rw [show (1080 : K) = 360*3 by ring, mul_eq_zero, e360]
    tauto
  unfold factor
  split_ifs <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, e6, e120, e360, e1080,
      one_ne_zero] <;> unfold target <;> grind

theorem special : width K (side 14960) = target K := by
  obtain ⟨lo, hi⟩ := limits K
  change width K mask = target K
  rw [← restriction K]
  refine le_antisymm ((stored K).upper (d := factor) (x := relationCode) (by omega)
    (fun i h => relations i (lo.trans h)) (fun i h _ => (vanishes K i).mpr h)) ?_
  exact (stored K).lower (d := factor) (x := pivotCode) (by omega)
    (fun i h => pivots i (h.trans_le hi))
    (fun i h z => h.not_ge ((vanishes K i).mp z))

theorem balanced_bound (s : V → Bool) (h : Balanced s) : target K ≤ width K s := by
  rcases middle K s h with e | e
  · rw [e, special]
  · exact (limits K).2.trans e

noncomputable def peak (time : V ≃ V) :=
  (range 15).sup fun k => width K (prefixCut time k)

theorem unavoidable (time : V ≃ V) : target K ≤ peak K time :=
  (balanced_bound K _ (halfway time)).trans
    (le_sup (s := range 15) (f := fun k => width K (prefixCut time k))
      (show 7 ∈ range 15 by decide))

theorem optimal : peak K order = target K := by
  refine le_antisymm (Finset.sup_le fun k hk => ?_) (unavoidable K order)
  by_cases e : k = 7
  · rw [e, at_seven, special]
  · have := mem_range.mp hk
    exact (unbalanced K k (by omega) e).trans (limits K).1

theorem least : IsLeast (Set.range (peak K)) (target K) :=
  ⟨⟨order, optimal K⟩, by rintro _ ⟨t,rfl⟩; exact unavoidable K t⟩

end Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Heawood
