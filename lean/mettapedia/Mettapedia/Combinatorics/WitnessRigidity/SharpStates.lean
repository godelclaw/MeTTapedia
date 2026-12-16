import Mettapedia.Combinatorics.WitnessRigidity.CentralCuts

/-!
# Three and five are optimal

The examples use a single affine polynomial. Every representation
by an additive statistic with the same input and output convention
must meet the state bound, regardless of its choice of labels.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J I K : Type*} [DecidableEq ι] [Fintype J] [Fintype I] [Field K]
  {U V : Finset ι} {f : Finset ι → K} {A : Finset (Finset ι)}

variable [Fintype ι] [DecidableEq K] {k : ℕ}

theorem withoutLayer_realizable (hn : Fintype.card ι = k+k)
    (hc : ∀ i : ℕ, 0 < i → i ≤ k → (i:K) ≠ 0) :
    Realizable K 1 (withoutLayer ι k) := by
  let f (z : Finset ι) := (z.card:K) - k
  have hf : LinearForm f := by
    refine ⟨-(k:K),fun _ => 1,fun z => ?_⟩
    simp [f,sub_eq_neg_add]
  refine ⟨f,hf.cost.degree,?_⟩
  ext z
  rw [mem_hits,mem_withoutLayer]
  change ((z.card:K) - k ≠ 0) ↔ _
  rw [Ne,sub_eq_zero,Ne,not_iff_not]
  refine ⟨fun e => ?_,fun e => by rw [e]⟩
  have := card_le_univ z
  rcases lt_trichotomy z.card k with h|h|h
  · exfalso
    apply hc (k-z.card) (by omega) (by omega)
    rw [Nat.cast_sub h.le,e,sub_self]
  · exact h
  · exfalso
    apply hc (z.card-k) (by omega) (by omega)
    rw [Nat.cast_sub h.le,e,sub_self]

theorem three_sharp (hp : (3:K) = 0) :
    let A := withoutLayer (Fin 4) 2
    A.card = 10 ∧ Realizable K 1 A ∧
      (∃ D : AdditiveCode (Fin 4) F, D.Describes A) ∧
      (∀ (G : Type*) [AddCommMonoid G] [DecidableEq G] [Fintype G]
        (D : AdditiveCode (Fin 4) G), D.Describes A → 3 ≤ Fintype.card G) := by
  dsimp only
  have hw : (withoutLayer (Fin 4) 2).card = 10 := by rw [withoutLayer_card]; decide
  have a : Realizable K 1 (withoutLayer (Fin 4) 2) := by
    refine withoutLayer_realizable (by decide) fun i hi hu => ?_
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
    · simp
    · push_cast
      exact fun he => one_ne_zero (show (1:K)=0 by linear_combination hp - he)
  obtain ⟨D,_,hd⟩ := a.three (m := 3) (by decide) (by rw [hw]; decide) hp
  exact ⟨hw,a,⟨D,hd⟩,fun G _ _ _ _ => central_size (by decide) (by decide) (by rw [hw]; decide)⟩

theorem five_sharp (ht : (2:K) ≠ 0) (hp : (3:K) ≠ 0) :
    let A := withoutLayer (Fin 8) 4
    A.card = 186 ∧ Realizable K 1 A ∧
      (∃ D : AdditiveCode (Fin 8) (ZMod 5), D.Describes A) ∧
      (∀ (G : Type*) [AddCommMonoid G] [DecidableEq G] [Fintype G]
        (D : AdditiveCode (Fin 8) G), D.Describes A → 5 ≤ Fintype.card G) := by
  dsimp only
  have hw : (withoutLayer (Fin 8) 4).card = 186 := by rw [withoutLayer_card]; decide
  have a : Realizable K 1 (withoutLayer (Fin 8) 4) :=
    withoutLayer_realizable (by decide) fun _ hi hu => cast_small ht hp hi hu
  obtain ⟨D,_,hd⟩ := a.five (m := 7) (by decide) (by rw [hw]; decide) ht hp
  exact ⟨hw,a,⟨D,hd⟩,fun G _ _ _ _ => central_size (by decide) (by decide) (by rw [hw]; decide)⟩

end Mettapedia.Combinatorics.WitnessRigidity
