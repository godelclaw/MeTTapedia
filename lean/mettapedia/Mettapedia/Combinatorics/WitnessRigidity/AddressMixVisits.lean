import Mettapedia.Combinatorics.WitnessRigidity.AddressMixHistories

/-!
# Every input crosses every central layer, even on a rejecting path
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead ResidualMemory SkipProgram AliasGrowth
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] {P : Finset I} {x y : Bits I}

variable {Y : Type} [Fintype I] [Fintype Y] {U : Finset Y} {C : Code I X}
variable {u : Y → Batch X} {d : ℕ} {a b : Bits Y}

variable {Q : Type} {M : Machine (I ⊕ Y) Q} {t s : ℕ} {v w : Bits (I ⊕ Y)}

omit [Fintype I] [Fintype Y] in
theorem stopped (ht : M.query (atState M w t) = none) : Flat (after M w t) := by
  intro v z hv
  obtain ⟨k,hk⟩ := (ResidualMemory.resume M _ t).mp hv
  rw [(replay M w t v).2] at hk
  have he (n : ℕ) : run M (pin M w t v) (atState M w t) n = atState M w t := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold run at ih ⊢
      rw [Function.iterate_succ_apply',ih]
      simp [step,ht]
  rw [he] at hk
  exact terminal hk v z hv

variable [Module 𝔽 X] [Fintype X]

theorem unhalted (hm : Wins M = test C u) (h : Balanced u d) (hd : 0 < d)
    (he : (used M w t).card ≤ 200*d) : M.query (atState M w t) ≠ none := by
  intro ht
  have hy := enough h he
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (used M w t)ᶜ.card by omega)
  obtain ⟨v,hv⟩ := possible hm h hd he
  have hn := mt used_iff.mpr (mem_compl.mp hj)
  obtain ⟨b,hb⟩ := (essential hm hv (.inr j)).mp hn
  have hf := stopped ht
  exact hb (funext fun _ => propext ⟨hf _ _,hf _ _⟩)

theorem passes (hm : Wins M = test C u) (hf : Free M) (h : Balanced u d) (hd : 0 < d)
    (w : Bits (I ⊕ Y)) {j : ℕ} (hj : j ≤ 200*d) :
    ∃ t, (used M w t).card = j := by
  have he : j ≤ (used M w (Fintype.card (I ⊕ Y))).card := by
    by_contra! hn
    exact unhalted hm h hd (hn.le.trans hj) (hf.total w)
  generalize Fintype.card (I ⊕ Y) = n at he
  induction n with
  | zero =>
    exact ⟨0,by simp [used,seen,SkipProgram.read] at he ⊢;omega⟩
  | succ n ih =>
    by_cases hn : j ≤ (used M w n).card
    · exact ih hn
    have := one_more M w n
    exact ⟨n+1,by omega⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
