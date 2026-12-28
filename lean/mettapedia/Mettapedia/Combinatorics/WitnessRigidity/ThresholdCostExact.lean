import Mettapedia.Combinatorics.WitnessRigidity.ThresholdCostPulses

/-!
# Simultaneous sharpness of the copy requirement at every threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {m t q : ℕ}

theorem before_card (ht : 0 < t) (ht' : t ≤ m) (i : Fin m) :
    (yes (stage m t i.val i.val)).card = t := by
  let a : Fin m := ⟨min i.val (t-1),by omega⟩
  let b : Fin m := ⟨max i.val (t-1),by omega⟩
  have he : yes (stage m t i.val i.val) = Iio a ∪ Icc i b := by
    ext j
    rw [stage_yes,mem_union,mem_Iio,mem_Icc]
    simp only [Fin.lt_def,Fin.le_def,a,b]
    omega
  have hd : Disjoint (Iio a) (Icc i b) := by
    intro s h₁ h₂ j hj
    have h₃ := mem_Iio.mp (h₁ hj)
    have h₄ := (mem_Icc.mp (h₂ hj)).1
    simp only [Fin.lt_def,Fin.le_def,a] at h₃ h₄
    omega
  rw [he,card_union_of_disjoint hd,Fin.card_Iio,Fin.card_Icc]
  simp only [a,b]
  omega

theorem after_card (ht : 0 < t) (ht' : t ≤ m) (i : Fin m) :
    (yes (stage m t i.val (i.val+1))).card + 1 = t := by
  have he : yes (stage m t i.val (i.val+1)) = (yes (stage m t i.val i.val)).erase i := by
    ext j
    rw [stage_yes,mem_erase,stage_yes,Ne,Fin.ext_iff]
    omega
  rw [he,card_erase_add_one (by rw [stage_yes]; omega)]
  exact before_card ht ht' i

theorem lower (ht : 0 < t) (ht' : t ≤ m) {b : ℕ}
    (h : Phases (Seen (bits (Fin m × Fin 3))) (fun x (_ : Unit) => result m t x) b) :
    m < b := by
  obtain ⟨a,ha,hm⟩ := h
  have h (n : ℕ) (hn : n ≤ m) : n ≤ a (stage m t n n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      let i : Fin m := ⟨n,hn⟩
      have hh := hm (seen_bits.mpr (stage_mono (m := m) (t := t) (n := n) le_rfl
        (Nat.le_succ n)))
      have hs := hm (seen_bits.mpr (stage_mono (m := m) (t := t) (b := n+1)
        (Nat.le_succ n) le_rfl))
      have hlt : a (stage m t n n) < a (stage m t n (n+1)) := by
        apply lt_of_le_of_ne hh.1
        intro he
        have h₁ : result m t (stage m t n n) = true :=
          (accept_iff _).mpr (before_card ht ht' i).ge
        have h₂ := (accept_iff _).mp (Bool.le_iff_imp.mp (hh.2 he ()) h₁)
        have h₃ : (yes (stage m t n (n+1))).card + 1 = t := after_card ht ht' i
        exact Nat.not_succ_le_self _ (h₃.trans_le h₂)
      exact (Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)).trans hs.1
  exact lt_of_le_of_lt (h m le_rfl) (ha _)

theorem exact_threshold (ht : 0 < t) (ht' : t ≤ m) :
    (∃ i n, i ≤ q ∧ Cost (bits (Fin m × Fin 3)) (result m t) i n) ↔ m < 2^q := by
  rw [← phases_iff]
  exact ⟨lower ht ht',upper _⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
