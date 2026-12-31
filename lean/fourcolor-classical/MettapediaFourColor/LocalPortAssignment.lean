import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

/-!
# Assigning requests to individual slots

If every request has three choices and a destination of capacity c
receives at most 3c requests, fixing one of the choices in advance
still permits an assignment for everyone. A group can lose two
incidences to the fixed choice. An actual shortfall would cost three.
-/
namespace FourColor.Augment.Local.Port.Assignment
open Finset
noncomputable section

variable {A B : Type} [Fintype A] [DecidableEq B]
  (cap : B → ℕ) (read : A → Finset B)

def tickets (a : A) : Finset (Σ b, Fin (cap b)) :=
  (read a).sigma fun _ => univ

omit [Fintype A] in
theorem seats (s : Finset A) :
    (s.biUnion (tickets cap read)).card = ∑ b ∈ s.biUnion read, cap b := by
  classical
  have eq : s.biUnion (tickets cap read) =
      (s.biUnion read).sigma fun b => (univ : Finset (Fin (cap b))) := by
    ext x
    simp [tickets]
  simp [eq,card_sigma]

theorem bound (load : ∀ b, (univ.filter fun a => b ∈ read a).card ≤ 3 * cap b)
    (s : Finset A) :
    ∑ a ∈ s, (read a).card ≤ 3 * (s.biUnion (tickets cap read)).card := by
  classical
  have count (a) (ha : a ∈ s) :
      (read a).card = ∑ b ∈ s.biUnion read, if b ∈ read a then (1 : ℕ) else 0 := by
    have sub : read a ⊆ s.biUnion read := fun b h => mem_biUnion.mpr ⟨a,ha,h⟩
    simp only [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub,Nat.cast_id]
  rw [seats,Finset.mul_sum,sum_congr rfl count,sum_comm]
  apply sum_le_sum
  intro b _
  rw [sum_boole]
  exact (card_le_card (filter_subset_filter _ (subset_univ s))).trans (load b)

theorem assign (load : ∀ b, (univ.filter fun a => b ∈ read a).card ≤ 3 * cap b)
    (demand : ∀ s : Finset A, 3 * s.card ≤ (∑ a ∈ s, (read a).card) + 2) :
    ∃ f : A → (Σ b, Fin (cap b)), Function.Injective f ∧ ∀ a, (f a).1 ∈ read a := by
  have enough (s : Finset A) : s.card ≤ (s.biUnion (tickets cap read)).card := by
    have upper := bound cap read load s
    have := demand s
    omega
  obtain ⟨f,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp enough
  exact ⟨f,inj,fun a => (mem_sigma.mp (hit a)).1⟩

theorem pin (load : ∀ b, (univ.filter fun a => b ∈ read a).card ≤ 3 * cap b)
    (many : ∀ a, 3 ≤ (read a).card)
    (marked : A → Prop) (single : ∀ a b, marked a → marked b → a = b)
    (target : A → B) (ok : ∀ a, marked a → target a ∈ read a) :
    ∃ f : A → (Σ b, Fin (cap b)), Function.Injective f ∧
      (∀ a, (f a).1 ∈ read a) ∧ ∀ a, marked a → (f a).1 = target a := by
  classical
  let choices (a : A) := if marked a then {target a} else read a
  have sub (a : A) : choices a ⊆ read a := by
    dsimp [choices]
    split_ifs with h
    · exact singleton_subset_iff.mpr (ok a h)
    exact Subset.rfl
  have less (b : B) : (univ.filter fun a => b ∈ choices a).card ≤ 3 * cap b :=
    le_trans (card_le_card
      (show ({a | b ∈ choices a} : Finset A) ⊆ ({a | b ∈ read a} : Finset A) from
      fun a m => mem_filter.mpr ⟨mem_univ _,sub a (mem_filter.mp m).2⟩)) (load b)
  have pay (s : Finset A) : 3 * s.card ≤ (∑ a ∈ s, (choices a).card) + 2 := by
    have size : (s.filter fun a => marked a).card ≤ 1 :=
      card_le_one.mpr fun x a y b => single x y (mem_filter.mp a).2 (mem_filter.mp b).2
    have bill : (∑ _a ∈ s, (3 : ℕ)) ≤
        ∑ a ∈ s, ((choices a).card + 2 * (if marked a then 1 else 0)) := by
      apply sum_le_sum
      intro a _
      by_cases h : marked a
      · simp [choices,h]
      simpa [choices,h] using many a
    rw [sum_add_distrib,← Finset.mul_sum,sum_boole,sum_const,nsmul_eq_mul] at bill
    simp only [Nat.cast_id] at bill
    omega
  obtain ⟨f,inj,hit⟩ := assign cap choices less pay
  refine ⟨f,inj,fun a => sub a (hit a),?_⟩
  intro a m
  simpa [choices,m] using hit a

end
end FourColor.Augment.Local.Port.Assignment
