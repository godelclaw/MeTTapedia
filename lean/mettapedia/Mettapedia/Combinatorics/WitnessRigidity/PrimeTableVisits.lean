import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableSupport

/-!
# Every read-once path reaches all counts through the last fully observable layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix AliasGrowth ResidualMemory SkipProgram
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] [Fintype I] {C : Code I X} {P : Finset I}
variable {p : ℕ} {x y : Bits I}

variable {Y : Type} [Fintype Y] {U : Finset Y} {a b : Bits Y}
variable {u : Y → Table p X} {ι : X ↪ ZMod p}

variable {Q : Type} {M : Machine (I ⊕ Y) Q} {t s k : ℕ} {v w : Bits (I ⊕ Y)}

variable [NeZero p] [Fintype X]

theorem shared (hm : Wins M = test C ι u) (h : Rich u k)
    (hv : k + (used M v s).card < Fintype.card Y)
    (hw : k + (used M w t).card < Fintype.card Y)
    (he : after M v s = after M w t) : seen M v s = seen M w t := by
  ext i
  apply not_iff_not.mp
  rw [essential hm h hv,essential hm h hw,he]

theorem unhalted (hm : Wins M = test C ι u) (h : Rich u k)
    (he : k + (used M w t).card < Fintype.card Y) :
    M.query (atState M w t) ≠ none := by
  intro ht
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (used M w t)ᶜ.card by rw [card_compl];omega)
  have hn := mt used_iff.mpr (mem_compl.mp hj)
  obtain ⟨b,hb⟩ := (essential hm h he (.inr j)).mp hn
  have hf := AddressMix.stopped ht
  exact hb (funext fun _ => propext ⟨hf _ _,hf _ _⟩)

theorem passes (hm : Wins M = test C ι u) (hf : Free M) (h : Rich u k)
    (w : Bits (I ⊕ Y)) {j : ℕ} (hj : k + j < Fintype.card Y) :
    ∃ t, (used M w t).card = j := by
  have he : j ≤ (used M w (Fintype.card (I ⊕ Y))).card := by
    by_contra! hn
    exact unhalted hm h (by omega) (hf.total w)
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

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
