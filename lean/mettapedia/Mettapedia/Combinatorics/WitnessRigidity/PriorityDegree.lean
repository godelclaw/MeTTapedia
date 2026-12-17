import Mettapedia.Combinatorics.WitnessRigidity.PriorityIdeals
import Mettapedia.Combinatorics.WitnessRigidity.CornerMinor

/-!
# The squarefree monomial budget

Every field gives the same count of allowed squarefree monomials.
An affine substitution of input bits preserves this degree bound.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {J : Type*} [Fintype J] [DecidableEq J] {K : Type*} [Field K]
  {A D E : Finset (Finset J)} {x y : Finset J} {k d : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → K}
  {p : Finset J → Finset ι}

open Observation

def terms (J : Type*) [Fintype J] (d : ℕ) :=
  univ.filter (fun t : Finset J => t.card ≤ d)

omit [DecidableEq J] in
@[simp] theorem mem_terms : x ∈ terms J d ↔ x.card ≤ d := by simp [terms]

omit [DecidableEq J] in
theorem terms_card (d : ℕ) :
    (terms J d).card = ∑ i ∈ range (d+1), (Fintype.card J).choose i := by
  have maps : Set.MapsTo Finset.card (↑(terms J d) : Set (Finset J)) (↑(range (d+1)) : Set ℕ) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_terms.mp h))
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro i hi
  have le : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
  have e : (terms J d).filter (fun x => x.card = i) =
      (univ : Finset J).powersetCard i := by
    ext x
    simp only [mem_filter,mem_terms,mem_powersetCard,subset_univ,true_and]
    exact and_iff_right_of_imp fun h => h.le.trans le
  rw [e,card_powersetCard,card_univ]

omit [DecidableEq J] in
theorem linear_size : (terms J 1).card = 1 + Fintype.card J := by
  rw [terms_card]
  simp [sum_range_succ]

omit [DecidableEq J] in
theorem quadratic_size :
    (terms J 2).card = 1 + Fintype.card J + (Fintype.card J).choose 2 := by
  rw [terms_card]
  simp [sum_range_succ]

theorem term_space (K : Type*) [Field K] (d : ℕ) :
    space K (terms J d) = power (bits K id) d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro u ⟨x,hx,rfl⟩
    exact power_mono (mem_terms.mp hx) (read_monomial K id x)
  intro u hu
  let V := space K (terms J d)
  have law : LinearLaw (fun v => v ∈ V) :=
    ⟨V.zero_mem,fun a b => V.add_mem a b,fun c {_} h => V.smul_mem c h⟩
  exact (power_id.mp hu).test id law (fun x hx => mono_mem (mem_terms.mpr hx))

theorem compose_mem (h : DegreeLE f d) (r : AffineBits K p) :
    (fun x => f (p x)) ∈ space K (terms J d) := by
  rw [term_space]
  have ok : ∀ g ∈ bits K (id : Finset ι → Finset ι),
      (fun x => g (p x)) ∈ power (bits K id) 1 := by
    rintro g ⟨i,rfl⟩
    exact power_one.mpr (r i)
  simpa only [mul_one] using pullback p ok (power_id.mpr h)

theorem term_rank (K : Type*) [Field K] (d : ℕ) :
    rankOn (space K (terms J d)) (Set.univ : Set (Finset J)) = (terms J d).card := by
  simpa using rank_faces K (terms J d)
    (show Downward (univ : Finset (Finset J)) from fun _ _ _ _ => mem_univ _)

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
