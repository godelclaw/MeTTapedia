import Mettapedia.Combinatorics.WitnessRigidity.LeastDyadic

/-!
# The affine obstruction at twice minimum includes indicators

A Boolean selector chooses one of two faces with complementary
free directions. Their disjoint union has full affine dimension,
even if encoding is unrestricted before the affine output map.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {B : ℕ}

open Spin Filtration Module

def selector (i : ι) (D T : Finset ι) :=
  monomial F (insert i D) + monomial F T - monomial F (insert i T)

omit [Fintype ι] in
theorem selector_value (i : ι) (D T x : Finset ι) :
    selector i D T x = if i ∈ x then monomial F D x else monomial F T x := by
  by_cases b : i ∈ x <;> simp [selector,monomial,insert_subset_iff,b]

theorem selector_weight (a : i ∉ D) (b : i ∉ T) :
    2 * weight (selector i D T) = 2^Dᶜ.card + 2^Tᶜ.card := by
  have e (x) : line (selector i D T) i x =
      present (monomial F T x) + present (monomial F D x) := by
    simp [line,selector_value,monomial,insert_sub a,erase_sub b]
  have z := sum_congr (s₁ := univ) rfl (fun x _ => e x)
  rw [line_sum,sum_add_distrib,present_sum,present_sum,monomial_weight,monomial_weight] at z
  exact z.trans (add_comm _ _)

theorem selector_rank (a : i ∉ D) (b : i ∉ T) (dis : Disjoint D T) :
    1 + Fintype.card ι ≤ finrank F (readings (selector i D T)) := by
  rw [← card_univ]
  refine edges_rank ⟨univ,by simp [selector_value,monomial]⟩ ?_
  intro j _
  by_cases u : j = i
  · subst j
    refine ⟨D ∪ T,by simp [a,b],?_,?_⟩ <;> simp [selector_value,monomial,a,b,
      subset_union_right]
    exact (subset_union_left.trans (subset_insert ..))
  by_cases t : j ∈ T
  · have d : j ∉ D := fun h => disjoint_left.mp dis h t
    refine ⟨insert i D,by simp [u,d],?_,?_⟩
    · simp [selector_value,monomial,subset_insert]
    simp [selector_value,monomial]
    exact (subset_insert ..).trans (subset_insert ..)
  refine ⟨T,t,?_,?_⟩ <;> simp [selector_value,monomial,b,Ne.symm u,subset_insert]

theorem full_dimension_indicator (h : Fintype.card ι = 2*m+1) (pos : 1 ≤ m) :
    ∃ f : Finset ι → F, Indicator f ∧ DegreeLE f (m+1) ∧ ¬ DegreeLE f m ∧
      weight f = 2 * 2^m ∧ 1 + Fintype.card ι ≤ finrank F (readings f) := by
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < (univ : Finset ι).card by rw [card_univ,h]; omega)
  have size := card_erase_of_mem (mem_univ i)
  rw [card_univ,h] at size
  have nz : 0 < (powersetCard m (univ.erase i)).card := by
    rw [card_powersetCard]
    exact Nat.choose_pos (by omega)
  obtain ⟨D,hd⟩ := card_pos.mp nz
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hd
  let T := (univ.erase i) \ D
  have z : T.card = m := by rw [card_sdiff_of_subset sub]; omega
  have a : i ∉ D := notMem_mono sub (notMem_erase i _)
  have b : i ∉ T := notMem_mono sdiff_subset (notMem_erase i _)
  have dis : Disjoint D T := disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 u
  have n : D ≠ T := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
    exact fun e => disjoint_left.mp dis hx (e ▸ hx)
  have d : insert i T ≠ insert i D := by
    intro eq
    have := congrArg (fun U : Finset ι => U.erase i) eq
    simp [erase_insert a,erase_insert b,Ne.symm n] at this
  have c : T ≠ insert i D := fun eq => b (eq.symm ▸ mem_insert_self ..)
  have cap : (insert i D).card = m+1 := by rw [card_insert_of_notMem a,sz]
  refine ⟨selector i D T,?_,?_,?_,?_,selector_rank a b dis⟩
  · intro x
    rw [selector_value]
    simp only [monomial]
    split_ifs <;> simp
  · exact ((((monomial_cost F (insert i D)).mono cap.le).add
      ((monomial_cost F T).mono (by omega))).sub
      ((monomial_cost F (insert i T)).mono (by rw [card_insert_of_notMem b,z]))).degree
  · intro low
    have u : coefficient (selector i D T) (insert i D) = 0 := by
      rw [coefficient,low _ (by omega),mul_zero]
    simp [selector,coefficient_sub,coefficient_add,coefficient_monomial,c,d] at u
  have w := selector_weight a b
  rw [show Dᶜ.card = m+1 by rw [card_compl,h,sz]; omega,
    show Tᶜ.card = m+1 by rw [card_compl,h,z]; omega,pow_succ] at w
  omega

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
