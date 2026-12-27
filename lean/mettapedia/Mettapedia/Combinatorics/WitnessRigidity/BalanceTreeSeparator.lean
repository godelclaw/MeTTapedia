import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeCenter

/-!
# A comparison bottleneck with bounded local moves
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable {A J D : Type*} [Fintype A] [Fintype J] [Fintype D]
variable {p q : J → A} {c : A → D} {e : J} {s : Finset A} {x : A} {n : ℕ}
variable {S : J → Finset A}

omit [Fintype D] in
theorem separator (hi : Internal p q c) (hc : Connects p q c)
    (hs : Function.Surjective (gradient p q)) (hcard : Fintype.card J < Fintype.card A)
    (hd : ∀ x, (incident p q x).card ≤ n)
    {k : ℕ} (hk : ∀ x, (cell c x).card = k) (hm : 1 < k) :
    ∃ e s, Cut p q c e s ∧ k - 1 ≤ n * s.card := by
  choose S h using small_cut hi hs
  obtain ⟨x,hx⟩ := center h hcard
  have hh : k ≤ 1 + ∑ j ∈ incident p q x, (S j).card := by
    conv => lhs;rw [← hk x]
    have hb := card_le_card (cover h hc hx)
    refine hb.trans ((card_insert_le _ _).trans ?_)
    rw [add_comm]
    exact Nat.add_le_add_left card_biUnion_le _
  have hn : (incident p q x).Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hh
    omega
  obtain ⟨e,_,he⟩ := exists_max_image _ (fun j => (S j).card) hn
  refine ⟨e,S e,h e,?_⟩
  have hl := sum_le_sum he
  rw [sum_const,smul_eq_mul] at hl
  have hu := hl.trans (Nat.mul_le_mul_right _ (hd x))
  omega

omit [Fintype D] [Fintype A] in
theorem degree [Fintype I] (hs : Function.Surjective (gradient p q))
    (name : J → I) (move : I → A → A)
    (ha : ∀ j, move (name j) (p j) = q j) (hb : ∀ j, move (name j) (q j) = p j)
    (x : A) : (incident p q x).card ≤ Fintype.card I := by
  have he (f : A → ℝ) (j : J) (hj : j ∈ incident p q x) :
      gradient p q f j = 0 ↔ f x = f (move (name j) x) := by
    change f (p j) - f (q j) = 0 ↔ _
    rw [sub_eq_zero]
    rcases (mem_filter.mp hj).2 with h|h
    · rw [← h,ha]
    rw [← h,hb,eq_comm]
  rw [← card_univ]
  apply card_le_card_of_injOn name (fun _ _ => mem_univ _)
  intro j hj l hl heq
  by_contra hn
  obtain ⟨f,hf⟩ := hs (fun i => if i = j then 1 else 0)
  have ht := he f j hj
  rw [heq,← he f l hl,hf] at ht
  simp [Ne.symm hn] at ht

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
