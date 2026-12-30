import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderConcat

/-!
# Largest single class under strict deviations in both directions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}

variable {I : Type*} [Fintype I]

def Stable (R : X → X → Prop) (c : X → X → ℝ) (S : Finset (I → X)) :=
  ∀ x ∈ S, ∀ y ∈ S, Dangerous R c I x y → x = y

theorem Stable.strict {S : Finset (I → X)} (h : Stable R c S) {x y}
    (hx : x ∈ S) (hy : y ∈ S) (hr : Power I R x y) (hn : x ≠ y) : 0 < bill c x y :=
  lt_of_not_ge (fun hb => hn (h _ hx _ hy ⟨hr,hb⟩))

variable [Fintype X]

def alpha (R : X → X → Prop) (c : X → X → ℝ) (n : ℕ) :=
  Nat.findGreatest (fun j => ∃ S : Finset (Fin n → X), Stable R c S ∧ S.card = j)
    (Fintype.card (Fin n → X))

theorem Stable.le {S : Finset (Fin n → X)} (h : Stable R c S) : S.card ≤ alpha R c n :=
  Nat.le_findGreatest (card_le_univ _) ⟨S,h,rfl⟩

theorem maximal (R : X → X → Prop) (c : X → X → ℝ) (n : ℕ) :
    ∃ S : Finset (Fin n → X), Stable R c S ∧ S.card = alpha R c n := by
  refine Nat.findGreatest_spec (P := fun j =>
    ∃ S : Finset (Fin n → X), Stable R c S ∧ S.card = j) (Nat.zero_le _) ?_
  exact ⟨∅,by simp [Stable],rfl⟩

theorem alpha_pos [Nonempty X] (R : X → X → Prop) (c : X → X → ℝ) (n : ℕ) :
    0 < alpha R c n := by
  let x : Fin n → X := fun _ => Classical.arbitrary X
  have hs : Stable R c {x} := by simp [Stable]
  exact lt_of_lt_of_le (by simp) hs.le

theorem product_bound (R : X → X → Prop) (c : X → X → ℝ) (n : ℕ) :
    Fintype.card X ^ n ≤ cost R c n * alpha R c n := by
  obtain ⟨f,hf⟩ := realize (Dangerous R c (Fin n))
  have hs (k) : Stable R c (univ.filter (fun x => f x = k)) :=
    fun x hx y hy hr => hf x y hr ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have he := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (fun _ _ => mem_univ _)
  have hh := he.le.trans (sum_le_sum fun k _ => (hs k).le)
  simpa [cost] using hh

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
