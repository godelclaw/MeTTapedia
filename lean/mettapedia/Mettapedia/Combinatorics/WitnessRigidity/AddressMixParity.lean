import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthLower
import Mettapedia.Combinatorics.WitnessRigidity.AddressMixMass

/-!
# Every uninspected site of an extendible history remains essential
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead ResidualMemory SkipProgram
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] {P : Finset I} {x y : Bits I}

variable {Y : Type} [Fintype I] [Fintype Y] {U : Finset Y} {C : Code I X}
variable {u : Y → Batch X} {d : ℕ} {a b : Bits Y}

variable {Q : Type} {M : Machine (I ⊕ Y) Q} {t s : ℕ} {v w : Bits (I ⊕ Y)}

theorem parity (hw : test C u w) : (∑ i, toField w i) = 0 := by
  rw [Fintype.sum_sum_type]
  have hh : test C u (Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr)) := hw
  exact even hh

theorem flip {Z : Type} [Fintype Z] (v w : Bits Z) (j : Z)
    (hj : v j ≠ w j) (he : ∀ i, i ≠ j → v i = w i) :
    (∑ i, toField v i) ≠ (∑ i, toField w i) := by
  have hh : ∑ i ∈ univ.erase j, toField v i = ∑ i ∈ univ.erase j, toField w i := by
    refine sum_congr rfl fun i hi => ?_
    unfold toField
    rw [he i (mem_erase.mp hi).1]
  rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (toField w) (mem_univ j),hh]
  intro hf
  have hn := add_right_cancel hf
  unfold toField at hn
  revert hj hn
  cases v j <;> cases w j <;> decide

theorem essential (hm : Wins M = test C u) (hv : after M w t v) (j : I ⊕ Y) :
    j ∉ seen M w t ↔ Essential (after M w t) j := by
  refine ⟨fun hn => ⟨!v j,?_⟩,absent⟩
  intro he
  have hh : fixBit (after M w t) j (!v j) v := he.symm ▸ hv
  change Wins M (pin M w t (AliasGrowth.changeBit v j (!v j))) at hh
  change Wins M (pin M w t v) at hv
  rw [hm] at hh hv
  refine flip _ _ j ?_ ?_ ((parity hh).trans (parity hv).symm)
  · simp [pin,hn,AliasGrowth.changeBit]
  intro i hi
  by_cases h : i ∈ seen M w t <;> simp [pin,h,AliasGrowth.change_other hi]

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
