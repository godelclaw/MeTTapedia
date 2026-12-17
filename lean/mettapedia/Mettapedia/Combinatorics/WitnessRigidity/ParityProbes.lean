import Mettapedia.Combinatorics.WitnessRigidity.DyadicRecovery

/-!
# Pure deletions by splitting a face into its two parity classes

Each proper deletion index supports two tables of equal weight.
Their coefficients differ only at that index.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {B : ℕ}
variable {A : Finset ι}

open Spin

def striped (D T x : Finset ι) :=
  monomial F T x * ∏ a ∈ D \ T, (1 + bit F a x)

omit [Fintype ι] in
theorem striped_expansion (D T x : Finset ι) :
    striped D T x = ∑ S ∈ (D \ T).powerset, monomial F (T ∪ S) x := by
  rw [striped,prod_one_add,mul_sum]
  apply sum_congr rfl
  intro S _
  rw [← monomial_eq]
  by_cases a : T ⊆ x <;> by_cases b : S ⊆ x <;>
    simp [monomial,union_subset_iff,a,b]

theorem striped_lead (h : T ⊆ D) : coefficient (striped D T) D = 1 := by
  have e : coefficient (striped D T) D =
      ∑ S ∈ (D \ T).powerset, coefficient (monomial F (T ∪ S)) D := by
    unfold coefficient
    simp_rw [striped_expansion,mul_sum]
    rw [sum_comm]
  rw [e,sum_eq_single_of_mem _ (mem_powerset.mpr (Subset.refl (D \ T)))]
  · have eq : T ∪ (D \ T) = D := by ext i; simp; grind
    rw [eq,coefficient_monomial]
    simp
  intro S hs n
  have ne : T ∪ S ≠ D := by
    intro eq
    apply n
    refine Subset.antisymm (mem_powerset.mp hs) ?_
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    rw [← eq] at a
    exact (mem_union.mp a).resolve_left b
  simp [coefficient_monomial,ne]

theorem striped_cost (h : T ⊆ D) : Cost (striped D T) D.card := by
  have b (a : ι) : Cost (fun x => 1 + bit F a x) 1 :=
    ((Cost.constant (1:F)).mono (by decide : 0 ≤ 1)).add (LinearForm.bit F a).cost
  have t := Cost.prod (D \ T) (g := fun a x => 1 + bit F a x)
    (c := fun _ => 1) (fun a _ => b a)
  have w := (monomial_cost F T).mul t
  rwa [sum_const_nat (fun _ _ => rfl),mul_one,card_sdiff_of_subset h,
    Nat.add_sub_of_le (card_le_card h)] at w

omit [Fintype ι] in
theorem striped_line (hi : i ∈ D \ T) (x : Finset ι) :
    line (striped D T + monomial F T) i x = present (monomial F T x) ∧
    line (striped D T - monomial F T) i x = present (monomial F T x) := by
  have nt := (mem_sdiff.mp hi).2
  let c := ∏ a ∈ (D \ T).erase i, (1 + bit F a x)
  have nz : c ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j _
    by_cases v : j ∈ x <;> simp [bit,v]
    decide
  have e : striped D T (x.erase i) = monomial F T x * c := by
    have same : ∏ a ∈ (D \ T).erase i, (1 + bit F a (x.erase i)) = c := by
      apply prod_congr rfl
      intro a ha
      simp [bit,(mem_erase.mp ha).1]
    unfold striped
    rw [← prod_erase_mul _ _ hi,same]
    simp [monomial,bit,erase_sub nt]
  have z : striped D T (insert i x) = monomial F T x * (c * (1+1)) := by
    have same : ∏ a ∈ (D \ T).erase i, (1 + bit F a (insert i x)) = c := by
      apply prod_congr rfl
      intro a ha
      simp [bit,(mem_erase.mp ha).1]
    unfold striped
    rw [← prod_erase_mul _ _ hi,same]
    simp [monomial,bit,insert_sub nt]
  have a : monomial F T (x.erase i) = monomial F T x := by simp [monomial,erase_sub nt]
  have b : monomial F T (insert i x) = monomial F T x := by simp [monomial,insert_sub nt]
  simp only [line,Pi.add_apply,Pi.sub_apply,e,z,a,b]
  by_cases u : T ⊆ x
  · simp only [monomial,ite_eq_left u]
    generalize c = d at nz ⊢
    revert d
    decide
  simp [monomial,u,present]

theorem striped_pair (h : T ⊆ D) (n : T ≠ D) (room : 2^Tᶜ.card ≤ 2*B) :
    Separates D T B := by
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (fun k : D ⊆ T => n (Subset.antisymm h k))
  have a := sum_congr (s₁ := univ) rfl (fun x _ => (striped_line hi x).1)
  have b := sum_congr (s₁ := univ) rfl (fun x _ => (striped_line hi x).2)
  rw [line_sum,present_sum,monomial_weight] at a b
  have eq : striped D T T = 1 := by
    have e : ∏ j ∈ D \ T, (1 + bit F j T) = 1 := by
      apply prod_eq_one
      intro j hj
      simp [bit,(mem_sdiff.mp hj).2]
    simp [striped,e,monomial]
  have c := striped_cost h
  have t := (monomial_cost F T).mono (card_le_card h)
  refine ⟨striped D T + monomial F T,striped D T - monomial F T,
    ⟨(c.add t).degree,by simp [coefficient_add,striped_lead h,coefficient_monomial,n],by omega⟩,
    ⟨(c.sub t).degree,by simp [coefficient_sub,striped_lead h,coefficient_monomial,n],by omega⟩,
    ?_,fun S ne => by simp [coefficient_add,coefficient_sub,coefficient_monomial,ne]⟩
  intro e
  have m : T ∈ models (striped D T + monomial F T) :=
    mem_filter.mpr ⟨mem_univ _,by simp [eq,monomial]; decide⟩
  rw [e] at m
  exact (mem_filter.mp m).2 (by simp [eq,monomial])

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
