import Mettapedia.Combinatorics.WitnessRigidity.AddressMixParity

/-!
# Each incomplete computation still has a successful continuation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead ResidualMemory SkipProgram AliasGrowth
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] {P : Finset I} {x y : Bits I}

variable {Y : Type} [Fintype I] [Fintype Y] {U : Finset Y} {C : Code I X}
variable {u : Y → Batch X} {d : ℕ} {a b : Bits Y}

variable {Q : Type} {M : Machine (I ⊕ Y) Q} {t s : ℕ} {v w : Bits (I ⊕ Y)}

def first (M : Machine (I ⊕ Y) Q) (w : Bits (I ⊕ Y)) (t : ℕ) :=
  univ.filter fun i => Sum.inl i ∈ seen M w t

theorem asks (hm : Wins M = test C u) (w : Bits (I ⊕ Y)) (t : ℕ)
    (x : Bits I) (a : Bits Y) :
    after M w t (Sum.elim x a) ↔
      good C u (splice (first M w t) (w ∘ Sum.inl) x)
        (splice (used M w t) (w ∘ Sum.inr) a) := by
  rw [after,hm,test]
  refine iff_of_eq (congrArg₂ (good C u) ?_ ?_)
  · funext i
    simp [pin,splice,first]
  funext j
  simp [pin,splice,used]

theorem same_answer (hm : Wins M = test C u)
    (he : after M v s = after M w t) (hs : seen M v s = seen M w t) :
    sameTail C u (first M v s) (used M v s) (v ∘ Sum.inl) (w ∘ Sum.inl)
        (v ∘ Sum.inr) (w ∘ Sum.inr) := by
  intro x a
  rw [← asks hm,he,asks hm]
  simp only [first,used,hs]

variable [Module 𝔽 X] [Fintype X]

omit [Fintype I] [Fintype X] in
theorem enough (h : Balanced u d) (he : (used M w t).card ≤ 200*d) :
    280*d ≤ (used M w t)ᶜ.card := by
  rw [card_compl,h.size]
  omega

theorem possible (hm : Wins M = test C u) (h : Balanced u d)
    (hd : 0 < d) (he : (used M w t).card ≤ 200*d) :
    ∃ v, after M w t v := by
  let x := w ∘ Sum.inl
  obtain ⟨b,hb⟩ := complete h hd (enough h he) C (splice (first M w t) x x) (w ∘ Sum.inr)
  exact ⟨Sum.elim x b,(asks hm ..).mpr hb⟩

theorem shared (hm : Wins M = test C u) (h : Balanced u d) (hd : 0 < d)
    (hv : (used M v s).card ≤ 200*d) (hw : (used M w t).card ≤ 200*d)
    (he : after M v s = after M w t) : seen M v s = seen M w t := by
  obtain ⟨_,ha⟩ := possible hm h hd hv
  obtain ⟨_,hb⟩ := possible hm h hd hw
  ext i
  apply not_iff_not.mp
  rw [essential hm ha,essential hm hb,he]

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
