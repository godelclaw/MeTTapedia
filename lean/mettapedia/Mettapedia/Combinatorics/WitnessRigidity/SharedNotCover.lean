import Mettapedia.Combinatorics.WitnessRigidity.SharedNotPriority

/-!
# A phase bound for all covers by convex sets, with a saving at each endpoint
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharedNot
open Finset InversionBatches
open scoped Classical

variable {X J : Type*}

noncomputable section

variable {I W : Type*} {R : X → W → Prop} {S : Pool X} {k : ℕ}
variable [Preorder X] {P : X → Prop}
variable {n m : ℕ} {a b w : W} {U : Finset W}

variable (hc : ∀ w, Between (fun x => R x w))
include hc

theorem plain (U : Finset W) (hu : U.Nonempty) :
    Nonempty (Schedule (Offered R U) (2*U.card-1)) := by
  obtain ⟨u,hu⟩ := hu
  have hh := priority R u (U.erase u) (fun _ => 2)
    (fun w _ => ⟨Status.convex (hc w)⟩)
  rw [insert_erase hu,sum_const,smul_eq_mul,card_erase_of_mem hu] at hh
  have hp := card_pos.mpr (show U.Nonempty from ⟨u,hu⟩)
  rwa [show 2*U.card-1 = 1 + (U.card-1)*2 by omega]

variable [OrderBot X] [OrderTop X]

theorem endpoints (ha : R ⊥ a) (hb : R ⊤ b) (U : Finset W) (hu : U.Nonempty)
    (h : ∀ x, ∃ i ∈ insert a (insert b U), R x i) :
    Nonempty (Schedule R (2*U.card+1)) := by
  obtain ⟨s⟩ := plain hc U hu
  have hd := Status.down (P := fun x => R x a)
    (fun _ _ hle => hc a bot_le hle ha)
  have he := Status.up (P := fun x => R x b)
    (fun _ _ hle hx => hc b hle le_top hx hb)
  have hp := card_pos.mpr hu
  exact ⟨(((s.prepend b he).prepend a hd).total h).weaken (by omega)⟩

theorem cover [Fintype W] (hq : 3 ≤ Fintype.card W) (h : ∀ x, ∃ w, R x w) :
    Nonempty (Schedule R (2*Fintype.card W-3)) := by
  obtain ⟨u,hu⟩ := h ⊥
  obtain ⟨v,hv⟩ := h ⊤
  by_cases hn : v = u
  · subst v
    exact ⟨fun _ => u,fun _ => 0,fun _ => hc u bot_le le_top hu hv,
      fun _ => by omega,monotone_const,fun _ _ _ _ => rfl⟩
  let U := (univ.erase u).erase v
  have he : v ∈ univ.erase u := by simp [hn]
  have hs : U.card = Fintype.card W - 2 := by
    unfold U
    rw [card_erase_of_mem he,card_erase_of_mem (mem_univ _),card_univ]
    omega
  have ht : insert u (insert v U) = univ := by
    unfold U
    rw [insert_erase he,insert_erase (mem_univ _)]
  rw [show 2*Fintype.card W-3 = 2*U.card+1 by omega]
  exact endpoints hc hu hv U (card_pos.mp (by omega)) (by simp [ht,h])

end

end Mettapedia.Combinatorics.WitnessRigidity.SharedNot
