import Mettapedia.Combinatorics.WitnessRigidity.PricedPatterns

/-!
# Centered eluder sequences are precisely ordered private patterns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Eluder
open Finset Priced
open scoped Classical

noncomputable section

variable {Q : Type*} {P : (Q → Bool) → Prop} {x y : Q → Bool}
variable {S T : Finset Q} {q : Q} {m n d : ℕ}

def agree (P : (Q → Bool) → Prop) (q : Q) (b : Bool) :=
  fun x => P x ∧ x q = b

def different (P : (Q → Bool) → Prop) (x : Q → Bool) (q : Q) (y : Q → Bool) :=
  P y ∧ y q ≠ x q

/-- At each step there is a possible challenger on that coordinate
agreeing with the center at all earlier coordinates. -/
def Sequence (P : (Q → Bool) → Prop) (x : Q → Bool) (S : Finset Q) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ q ∈ S, (∃ y, different P x q y) ∧ Sequence (agree P q (x q)) x S n

theorem Sequence.mono (h : Sequence P x S n) (hs : S ⊆ T) :
    Sequence P x T n := by
  induction n generalizing P with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨i,hi,hy,h⟩ := h
    exact ⟨i,hs hi,hy,ih h⟩

theorem to_pattern (h : Sequence P x S n) : Triangular (different P x) S n := by
  induction n generalizing P with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨q,hq,⟨y,hy⟩,ht⟩ := h
    obtain ⟨u,v,_,hu,hv,ht⟩ := ih ht
    let a : Fin (n+1) → Q := Fin.cons q u
    let b : Fin (n+1) → Q → Bool := Fin.cons y v
    have hh (i : Fin (n+1)) : different P x (a i) (b i) := by
      cases i using Fin.cases with
      | zero => exact hy
      | succ i => exact ⟨(hv i).1.1,(hv i).2⟩
    have he (i j : Fin (n+1)) (hij : i ≤ j) (h : different P x (a i) (b j)) :
        i = j := by
      cases j using Fin.cases with
      | zero => exact le_antisymm hij (Fin.zero_le _)
      | succ j =>
        cases i using Fin.cases with
        | zero => exact False.elim (h.2 (hv j).1.2)
        | succ i =>
          exact congrArg Fin.succ (ht i j (Fin.succ_le_succ_iff.mp hij) ⟨(hv j).1,h.2⟩)
    refine ⟨a,b,?_,?_,hh,he⟩
    · intro i j h
      rcases le_total i j with hij | hij
      · exact he i j hij (h.symm ▸ hh j)
      · exact (he j i hij (h ▸ hh i)).symm
    · intro i
      cases i using Fin.cases with
      | zero => exact hq
      | succ i => exact hu i

theorem of_pattern (h : Triangular (different P x) S n) : Sequence P x S n := by
  induction n generalizing P with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨u,v,hi,hu,hv,he⟩ := h
    refine ⟨u 0,hu _,⟨v 0,hv _⟩,ih ⟨u ∘ Fin.succ,v ∘ Fin.succ,
      hi.comp (Fin.succ_injective n),fun i => hu _,?_,?_⟩⟩
    · intro i
      refine ⟨⟨(hv i.succ).1,?_⟩,(hv i.succ).2⟩
      by_contra hn
      exact Fin.succ_ne_zero i (he 0 i.succ (Fin.zero_le _) ⟨(hv i.succ).1,hn⟩).symm
    · intro i j hij h
      exact (Fin.succ_injective n) (he _ _ (Fin.succ_le_succ_iff.mpr hij) ⟨h.1.1,h.2⟩)

theorem sequence_iff :
    Sequence P x S n ↔ ∃ p : Q → ℕ, n ≤ width (different P x) (fixed p) S :=
  (Iff.intro to_pattern of_pattern).trans triangular_iff

theorem Sequence.bound (h : Sequence P x S n) : n ≤ S.card := by
  obtain ⟨p,hp⟩ := sequence_iff.mp h
  obtain ⟨T,ht,he,_⟩ := le_width_iff.mp hp
  exact he ▸ card_le_card ht

end

end Mettapedia.Combinatorics.WitnessRigidity.Eluder
