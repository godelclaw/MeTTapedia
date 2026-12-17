import Mettapedia.Combinatorics.WitnessRigidity.ProbeSwaps

/-!
# A pair that hides one lower-layer coefficient

Delete two sites i and j and introduce one outside variable.
Where the new monomial is active the two tables read opposite
diagonals of the Boolean square. They agree everywhere else.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}

open Spin

variable {j : ι}

def corner (D T : Finset ι) (i j : ι) :=
  monomial F D + monomial F (insert i T) + monomial F (insert j T)

omit [Fintype ι] in
theorem diag_iff (e : D \ T = {i,j}) (u : T ⊆ x) : D ⊆ x ↔ i ∈ x ∧ j ∈ x := by
  have eq : D ∪ T = insert i (insert j T) := by
    rw [← sdiff_union_self_eq_union,e]
    simp
  have : D ∪ T ⊆ x ↔ i ∈ x ∧ j ∈ x := by rw [eq]; simp [insert_subset_iff,u]
  simpa only [union_subset_iff,u,and_true] using this

omit [Fintype ι] in
theorem corner_counts (e : D \ T = {i,j}) (x : Finset ι) :
    present (corner D T i j x) + 3 * present (monomial F (D ∪ T) x) =
      present (monomial F D x) + present (monomial F (insert i T) x) +
        present (monomial F (insert j T) x) ∧
    present ((corner D T i j - monomial F T) x) + present (corner D T i j x) +
      2 * present (monomial F (D ∪ T) x) =
      2 * present (monomial F D x) + present (monomial F T x) := by
  by_cases u : T ⊆ x
  · have d := diag_iff e u
    by_cases v : i ∈ x <;> by_cases w : j ∈ x <;>
      simp only [corner,Pi.sub_apply,Pi.add_apply,monomial,union_subset_iff,insert_subset_iff,
        d,u,v,w] <;> decide
  by_cases v : D ⊆ x <;>
    simp only [corner,Pi.sub_apply,Pi.add_apply,monomial,union_subset_iff,insert_subset_iff,
      u,v,and_false] <;> decide

theorem corner_volume (e : D \ T = {i,j}) :
    weight (corner D T i j) + 3 * 2^(D ∪ T)ᶜ.card =
      2^Dᶜ.card + 2^(insert i T)ᶜ.card + 2^(insert j T)ᶜ.card ∧
    weight (corner D T i j - monomial F T) + weight (corner D T i j) + 2 * 2^(D ∪ T)ᶜ.card =
      2 * 2^Dᶜ.card + 2^Tᶜ.card := by
  constructor
  · have s := sum_congr (s₁ := univ) rfl (fun x _ => (corner_counts e x).1)
    simpa only [sum_add_distrib,← mul_sum,present_sum,monomial_weight] using s
  have s := sum_congr (s₁ := univ) rfl (fun x _ => (corner_counts e x).2)
  simpa only [sum_add_distrib,← mul_sum,present_sum,monomial_weight] using s

theorem corner_weight (h : T ∈ grid D 2 1) (e : D \ T = {i,j}) :
    2 * weight (corner D T i j) = 3 * 2^Dᶜ.card ∧
      2 * weight (corner D T i j - monomial F T) = 3 * 2^Dᶜ.card := by
  obtain ⟨a,b⟩ := grid_mem.mp h
  have ni := (mem_sdiff.mp (show i ∈ D \ T by rw [e]; simp)).2
  have nj := (mem_sdiff.mp (show j ∈ D \ T by rw [e]; simp)).2
  have cap := sizes D T
  have mi : (insert i T)ᶜ.card = Dᶜ.card := by rw [card_compl,card_compl,card_insert_of_notMem ni]; omega
  have mj : (insert j T)ᶜ.card = Dᶜ.card := by rw [card_compl,card_compl,card_insert_of_notMem nj]; omega
  have s := corner_volume e
  rw [mi,mj] at s
  have u := volume D T
  have v := volume T D
  rw [b] at u
  rw [union_comm,a] at v
  constructor <;> omega

theorem corner_pair (h : T ∈ grid D 2 1) :
    ∃ f g : Finset ι → F, Instance D f ∧ Instance D g ∧
      2 * weight f = 3 * 2^Dᶜ.card ∧ 2 * weight g = 3 * 2^Dᶜ.card ∧
      coefficient f D = 1 ∧ coefficient g D = 1 ∧ models f ≠ models g ∧
      ∀ S, T ≠ S → coefficient f S = coefficient g S := by
  obtain ⟨a,b⟩ := grid_mem.mp h
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp a
  obtain ⟨_,ni⟩ := mem_sdiff.mp (show i ∈ D \ T by rw [e]; simp)
  obtain ⟨_,nj⟩ := mem_sdiff.mp (show j ∈ D \ T by rw [e]; simp)
  have miss := missing a (by decide)
  have no := missing b (by decide)
  have nt : T ≠ D := fun he => no he.subset
  have iv : insert i T ≠ D := fun he => no ((subset_insert _ _).trans he.subset)
  have jv : insert j T ≠ D := fun he => no ((subset_insert _ _).trans he.subset)
  let f := corner D T i j
  let g := f - monomial F T
  have cap := sizes D T
  have cost : Cost f D.card := by
    refine ((monomial_cost F D).add ((monomial_cost F (insert i T)).mono ?_)).add
      ((monomial_cost F (insert j T)).mono ?_)
    · rw [card_insert_of_notMem ni]; omega
    rw [card_insert_of_notMem nj]; omega
  have cf : coefficient f D = 1 := by
    simp [f,corner,coefficient_add,coefficient_monomial,iv,jv]
  have hid (S) (v : T ≠ S) : coefficient f S = coefficient g S := by
    simp [g,coefficient_sub,coefficient_monomial,v]
  have cg := (hid D nt).symm.trans cf
  obtain ⟨w,z⟩ : 2 * weight f = 3 * 2^Dᶜ.card ∧ 2 * weight g = 3 * 2^Dᶜ.card :=
    corner_weight h e
  have := base_weight D
  refine ⟨f,g,⟨cost.degree,by rw [cf]; decide,by omega⟩,
    ⟨(cost.sub ((monomial_cost F T).mono (by omega))).degree,by rw [cg]; decide,by omega⟩,
    w,z,cf,cg,?_,hid⟩
  have zero : f T = 0 := by simp [f,corner,monomial,miss,insert_subset_iff,ni,nj]
  have m : T ∈ models g := mem_filter.mpr ⟨mem_univ _,by simp [g,zero,monomial]⟩
  intro eq
  rw [← eq] at m
  exact (mem_filter.mp m).2 zero

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
