import Mettapedia.Combinatorics.WitnessRigidity.SharedNotCover

/-!
# Sharp phase budgets for verification and selection on a bounded order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharedNot
open Finset InversionBatches
open scoped Classical

variable {X J : Type*}

noncomputable section

variable {I W : Type*} {R : X → W → Prop} {S : Pool X} {k : ℕ}
variable [Preorder X] {P : X → Prop}
variable {e : W → J → Bool}
variable [Fintype W] [OrderBot X] [OrderTop X]

def phasesNeeded (q : ℕ) := if q ≤ 1 then 1 else if q = 2 then 2 else 2*q-3

theorem sufficient (hc : ∀ w, Between (fun x => R x w)) (h : ∀ x, ∃ w, R x w) :
    Nonempty (Schedule R (phasesNeeded (Fintype.card W))) := by
  by_cases hq : 3 ≤ Fintype.card W
  · rw [phasesNeeded,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact cover hc hq h
  obtain ⟨u,hu⟩ := h ⊥
  obtain ⟨v,hv⟩ := h ⊤
  by_cases hn : v = u
  · subst v
    exact ⟨fun _ => u,fun _ => 0,fun _ => hc u bot_le le_top hu hv,
      fun _ => by unfold phasesNeeded;split <;> first | decide | split <;> omega,
      monotone_const,fun _ _ _ _ => rfl⟩
  have he : ({u,v} : Finset W).card = 2 := by simp [Ne.symm hn]
  have hl := (card_le_univ ({u,v} : Finset W))
  have hs : Fintype.card W = 2 := by omega
  have ht : ({u,v} : Finset W) = univ := eq_univ_of_card _ (he.trans hs.symm)
  have hu' := Status.down (P := fun x => R x u)
    (fun _ _ hle => hc u bot_le hle hu)
  rw [hs,show phasesNeeded 2 = 1+1 by rfl]
  exact ⟨((fallback R v).prepend u hu').total (by rw [ht];simp [h])⟩

theorem verify_to_select [Fintype X] [Fintype J] (hs : OrderReads S) (he : Code e)
    (h : ∀ x, ∃ w, R x w) (hv : Verifies S e R 1)
    (hk : phasesNeeded (Fintype.card W) ≤ 2^k) : Selects S e R k := by
  obtain ⟨s⟩ := sufficient ((verify_iff hs he).mp hv) h
  exact (select_iff hs he).mpr ⟨s.weaken hk⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SharedNot
