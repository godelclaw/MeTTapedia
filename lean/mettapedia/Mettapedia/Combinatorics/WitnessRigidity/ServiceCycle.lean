import Mettapedia.Combinatorics.WitnessRigidity.ServiceOrientation

/-!
# Optimal simultaneous choice and a strict gap against every sequential policy
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
open Finset Service SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


theorem cyclic_histogram (f : ℚ → ℚ) :
    ∑ z, f (load cyclic z) = 8 * f 216 + 6 * f 270 + 12 * f 1080 + f 3375 := by
  rw [histogram_form]
  simp only [Fin.sum_univ_three,load_raw]
  change ((f 216 + f 216 + f 270) + (f 216 + f 216 + f 1080) + (f 270 + f 270 + f 1080)) +
    ((f 216 + f 216 + f 270) + (f 216 + f 216 + f 1080) + (f 1080 + f 1080 + f 1080)) +
    ((f 270 + f 1080 + f 1080) + (f 270 + f 1080 + f 1080) + (f 1080 + f 1080 + f 3375)) = _
  ring

theorem pure_histogram (f : ℚ → ℚ) :
    ∑ z, f (load pureB z) = 8 * f 216 + 12 * f 540 + 6 * f 1350 + f 3375 := by
  rw [histogram_form]
  simp only [Fin.sum_univ_three,load_raw]
  change ((f 216 + f 216 + f 540) + (f 216 + f 216 + f 540) + (f 540 + f 540 + f 1350)) +
    ((f 216 + f 216 + f 540) + (f 216 + f 216 + f 540) + (f 540 + f 540 + f 1350)) +
    ((f 540 + f 540 + f 1350) + (f 540 + f 540 + f 1350) + (f 1350 + f 1350 + f 3375)) = _
  ring

theorem cyclic_cost : bill W cyclic 999 = 3348 := by
  change (∑ z, max (load cyclic z - 999) 0) = _
  rw [cyclic_histogram (fun x => max (x-999) 0)]
  norm_num

theorem three_optimum (a : Word) :
    (admissible cyclic ∧ bill W cyclic 999 = 3348) ∧
    (∀ M : Rule 3, admissible M → 3348 ≤ bill W M 999) ∧
    (∃ M, Sequential M univ a ∧ bill W M 999 = 3402) ∧
    (∀ M, Sequential M univ a → 3402 ≤ bill W M 999) :=
  ⟨⟨cyclic_valid,cyclic_cost⟩,fun _ => three_lower,sequential_cost a⟩

theorem no_first_site (a : Word) : ¬Sequential cyclic univ a := by
  intro h
  have hh := (sequential_cost a).2 _ h
  rw [cyclic_cost] at hh
  norm_num at hh

def misses (M : Rule 3) (b : ℕ) :=
  Shortfall ask (offers (successes (joint 3 test) (spliceList menu M))) 999 b

theorem assignment_gap (a : Word) :
    misses cyclic 3348 ∧
    (∀ M, admissible M → ¬misses M 3347) ∧
    (∃ M, Sequential M univ a ∧ misses M 3402) ∧
    (∀ M, Sequential M univ a → ¬misses M 3401) := by
  refine ⟨(bill_iff cyclic_valid _ _).mpr ?_,?_,?_,?_⟩
  · exact cyclic_cost.le
  · intro M hm h
    have hh := (three_lower hm).trans ((bill_iff hm _ _).mp h)
    norm_num at hh
  · obtain ⟨M,hs,h⟩ := (sequential_cost a).1
    refine ⟨M,hs,(bill_iff ((admissible_iff _).mpr hs.separated) _ _).mpr ?_⟩
    exact h.le
  intro M hs h
  have hh := ((sequential_cost a).2 M hs).trans
    ((bill_iff ((admissible_iff _).mpr hs.separated) _ _).mp h)
  norm_num at hh

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceChoice
