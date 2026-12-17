import Mettapedia.Combinatorics.WitnessRigidity.ExceptionalOrders

/-!
# A three-dimensional bound with orders of cancellation

A direction contributes a quarter of the ordinary minimum for each
unit of cost. The first three dimensions can be charged together,
even when some of them exhibit additional cancellation.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}

/-- The order profile of any subspace of up to three independent
weighted centered affine directions controls the support size. -/
theorem Family.bound (hs : Family f Y V) (p : Pivot f Y) (dim : finrank F V ≤ 3) :
    Bound f Y V := by
  induction Y using Finset.induction_on generalizing V f with
  | empty =>
    by_cases h : 0 < finrank F (level V ((∅ : Finset ι).card+2))
    · exact higher hs p dim h
    have := hs.rank p
    have m : (∅ : Finset ι).card = 0 := rfl
    have := Submodule.finrank_mono (level_le V (∅ : Finset ι).card)
    have := Submodule.finrank_mono (level_le V ((∅ : Finset ι).card+1))
    have z : cost V (∅ : Finset ι).card + 4 ≤ 4 * weight f := by unfold cost; omega
    exact sufficient z (by rw [m,pow_zero,mul_one])
  | @insert i Y hi ih =>
    by_cases high : 0 < finrank F (level V ((insert i Y).card+2))
    · exact higher hs p dim high
    have top := Nat.eq_zero_of_not_pos high
    by_cases ok₁ : Preserved V i (insert i Y).card
    · by_cases ok₂ : Preserved V i ((insert i Y).card+1)
      · have d (b : Bool) := ih (hs.branch hi b) (branch_pivot p hi b)
          ((Submodule.finrank_map_le _ _).trans dim)
        have u := d false
        have v := d true
        have ord := hs.order p
        rw [card_insert_of_notMem hi] at ok₁ ok₂ top ord
        have pay := cost_split (m := Y.card) ord ok₁ ok₂ top
        have t := Nat.mul_le_mul_right (2^Y.card) pay
        unfold Bound at u v ⊢
        rw [card_insert_of_notMem hi,pow_succ,← split i false f]
        simp only [Bool.not_false]
        linarith
      obtain ⟨small,g,a,l,_⟩ := hs.link ok₂
      exact second_link hs p hi dim top (by omega) a l
    exact first_link hs p hi dim top ok₁

omit [DecidableEq ι] in
/-- Keeping the readings that vanish at a separating point drops
exactly one dimension. -/
theorem drop (mem : u ∈ V) (nz : u x ≠ 0) :
    finrank F (annihilate V x) + 1 = finrank F V := by
  have proper : annihilate V x < V :=
    lt_of_le_not_ge inf_le_left (fun h => nz (LinearMap.mem_ker.mp (h mem).2))
  have := Submodule.finrank_lt_finrank_of_lt proper
  have := eval_rank V x
  omega

omit [DecidableEq ι] in
theorem extract (h : r ≤ finrank F V) : ∃ U ≤ V, finrank F U = r := by
  induction n : finrank F V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases e : finrank F V = r
    · exact ⟨V,le_rfl,e⟩
    obtain ⟨u,mem,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt Submodule.finrank_eq_zero.mpr (show finrank F V ≠ 0 by omega))
    obtain ⟨x,nz⟩ : ∃ x, u x ≠ 0 := by
      by_contra! a
      exact ne (funext a)
    have := drop mem nz
    obtain ⟨U,hU,a⟩ := ih (finrank F (annihilate V x)) (by omega)
      (V := annihilate V x) (by omega) rfl
    exact ⟨U,hU.trans inf_le_left,a⟩

theorem Family.rank_lt (hs : Family f Y V) (p : Pivot f Y)
    (t : 4 * weight f < 7 * 2^Y.card) : finrank F V ≤ 2 := by
  by_contra! q
  obtain ⟨U,hU,eq⟩ := extract (show 3 ≤ finrank F V by omega)
  have h : Family f Y U := fun u hu => hs u (hU hu)
  have z := h.bound p eq.le
  have k : 7 ≤ cost U Y.card + 4 := by unfold cost; omega
  exact t.not_ge ((Nat.mul_le_mul_right _ k).trans z)

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
