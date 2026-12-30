import Mettapedia.Combinatorics.WitnessRigidity.AddressMixVisits
import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableToggle

/-!
# Detecting every uninspected site from a residual function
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

theorem asks (hm : Wins M = test C ι u) (w : Bits (I ⊕ Y)) (t : ℕ)
    (x : Bits I) (a : Bits Y) :
    after M w t (Sum.elim x a) ↔
      good C ι u (splice (first M w t) (w ∘ Sum.inl) x)
        (splice (used M w t) (w ∘ Sum.inr) a) := by
  rw [after,hm,test]
  refine iff_of_eq (congrArg₂ (good C ι u) ?_ ?_)
  · funext i
    simp [pin,splice,first]
  funext j
  simp [pin,splice,used]

theorem same_answer (hm : Wins M = test C ι u)
    (he : after M v s = after M w t) (hs : seen M v s = seen M w t) :
    sameTail C ι u (first M v s) (used M v s) (v ∘ Sum.inl) (w ∘ Sum.inl)
        (v ∘ Sum.inr) (w ∘ Sum.inr) := by
  intro x a
  rw [← asks hm,he,asks hm]
  simp only [first,used,hs]

omit [Fintype I] [Fintype Y] in
theorem change_left (x : Bits I) (a : Bits Y) (i : I) (b : Bool) :
    Sum.elim (changeBit x i b) a = changeBit (Sum.elim x a) (.inl i) b := by
  funext j
  cases j with
  | inl t =>
    by_cases h : t = i
    · subst t;simp [changeBit]
    simp [change_other,h]
  | inr t => simp [change_other]

omit [Fintype I] [Fintype Y] in
theorem change_right (x : Bits I) (a : Bits Y) (i : Y) (b : Bool) :
    Sum.elim x (changeBit a i b) = changeBit (Sum.elim x a) (.inr i) b := by
  funext j
  cases j with
  | inr t =>
    by_cases h : t = i
    · subst t;simp [changeBit]
    simp [change_other,h]
  | inl t => simp [change_other]

theorem silent {Z : Type} {f : Test Z} {j : Z} (h : ¬Essential f j) (v : Bits Z) :
    f (changeBit v j false) ↔ f (changeBit v j true) :=
  iff_of_eq (congrFun ((ignore h false).trans (ignore h true).symm) v)

variable [NeZero p] [Fintype X]

structure Rich (u : Y → Table p X) (k : ℕ) : Prop where
  large : 3 < p
  low : ∀ j, u j none ≠ 0
  spread : ∀ U : Finset Y, k ≤ U.card → WalkMix.Near p (sumBits u U)

theorem essential (hm : Wins M = test C ι u) (h : Rich u k)
    (hu : k + (used M w t).card < Fintype.card Y) (j : I ⊕ Y) :
    j ∉ seen M w t ↔ Essential (after M w t) j := by
  refine ⟨fun hn => ?_,absent⟩
  by_contra he
  cases j with
  | inl i =>
    have hi : i ∉ first M w t := by simp [first,hn]
    have hs := (h.spread (used M w t)ᶜ (by rw [card_compl];omega)).onto
    apply first_bit h.large hs hi C ι (w ∘ Sum.inl) (w ∘ Sum.inr)
    intro c
    rw [← asks hm,← asks hm,change_left,change_left]
    exact silent he _
  | inr j =>
    have hj := mt used_iff.mp hn
    have hs := (h.spread (insert j (used M w t))ᶜ (by rw [card_compl,card_insert_of_notMem hj];omega)).onto
    apply second_bit h.large hj hs (h.low j) C ι
      (splice (first M w t) (w ∘ Sum.inl) (w ∘ Sum.inl)) (w ∘ Sum.inr)
    intro c
    rw [← asks hm,← asks hm,change_right,change_right]
    exact silent he _

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
