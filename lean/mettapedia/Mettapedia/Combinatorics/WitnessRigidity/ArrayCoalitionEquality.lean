import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionPacking

/-!
# The two budgets detecting equality in the full partial coverage curve
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

variable {I J K : Type} {S A B : Finset I} {T U F : Finset J} {R : I → J → Prop}
variable {u n m b k d t w p r l s q a g : ℕ}


def affected (A : Finset I) (R : I → J → Prop) (j : J) := A.filter fun i => R i j

theorem accounting (A : Finset I) (R : I → J → Prop) (F : Finset J) :
    (F.biUnion (affected A R)).card + (exposed A R F).card = A.card := by
  have he : exposed A R F = A \ F.biUnion (affected A R) := by
    ext i
    simp only [mem_sdiff,mem_biUnion,mem_exposed,affected,mem_filter]
    grind
  have hs : F.biUnion (affected A R) ⊆ A := by
    intro i hi
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hj).1
  rw [he,add_comm,card_sdiff_add_card_eq_card hs]

def Sparse (A : Finset I) (R : I → J → Prop) (q r : ℕ) :=
  (∀ j, (affected A R j).card ≤ q+1) ∧ ∀ T, Full (affected A R) q T → T.card ≤ r

theorem Sparse.eq (h : Hits A R T) (he : A.card = q*optimum A R + r)
    (hr : r ≤ optimum A R) (hs : Sparse A R q r) (t : ℕ) :
    remaining A R t = q*(optimum A R-t)+(r-t) := by
  refine le_antisymm (h.balanced he hr _) ?_
  obtain ⟨F,hF,hc⟩ := minimizer A R t
  obtain ⟨U,hu,hg,hh⟩ := saving hs.1 F
  have := hs.2 _ hg
  have := (card_le_card hu).trans hF
  have := accounting A R F
  have := Nat.mul_le_mul_left q hF
  rw [Nat.mul_sub]
  rcases le_total t (optimum A R) with ht|ht
  · have := Nat.mul_le_mul_left q ht
    omega
  have := Nat.mul_le_mul_left q ht
  omega

theorem sparse_of_two (he : A.card = q*optimum A R + r)
    (h₁ : remaining A R 1 = q*(optimum A R-1)+(r-1))
    (h₂ : remaining A R (r+1) = q*(optimum A R-(r+1))+(r-(r+1))) :
    Sparse A R q r := by
  constructor
  · intro j
    have hh := remaining_le A R (F := {j}) (by simp : ({j} : Finset J).card ≤ 1)
    have hc := accounting A R {j}
    rw [singleton_biUnion] at hc
    rw [Nat.mul_sub_one] at h₁
    omega
  intro T ht
  by_contra! h
  obtain ⟨F,hF,hc⟩ := exists_subset_card_eq (show r+1 ≤ T.card from h)
  have hh := remaining_le A R hc.le
  have hf := accounting A R F
  rw [(ht.mono hF).size,hc,add_mul,one_mul] at hf
  rw [Nat.mul_sub] at h₂
  omega

theorem two_tests (h : Hits A R T) (he : A.card = q*optimum A R + r)
    (hr : r ≤ optimum A R) :
    (∀ t, remaining A R t = q*(optimum A R-t)+(r-t)) ↔ Sparse A R q r :=
  ⟨fun hh => sparse_of_two he (hh 1) (hh _),fun hs => hs.eq h he hr⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
