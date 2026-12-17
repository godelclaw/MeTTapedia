import Mettapedia.Combinatorics.WitnessRigidity.CubicBalance

/-!
# Splitting the last face at the threshold

The cubic selector balances a face that meets the leading one
at a single corner. Including that corner completes its smaller
part, so no weight is lost to rounding.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {B : ℕ}

open Spin

theorem unused_tally (h : Uses Tᶜ f) :
    ∑ x ∈ univ, (if T ⊆ x then present (f x) else 0) = tally Tᶜ f := by
  rw [← sum_filter,tally]
  apply sum_bij' (fun x _ => x ∩ Tᶜ) (fun z _ => z ∪ T)
  · intro x _
    exact mem_powerset.mpr inter_subset_right
  · intro z _
    exact mem_filter.mpr ⟨mem_univ _,subset_union_right⟩
  · intro x hx
    have := (mem_filter.mp hx).2
    ext i
    simp
    grind
  · intro z hz
    ext i
    have no : i ∈ z → i ∉ T := fun a => mem_compl.mp (mem_powerset.mp hz a)
    simp
    tauto
  · intro x _
    rw [← h x]

theorem cubic_volume (all : D ∪ T = univ) (use : Uses Tᶜ f)
    (ind : Indicator f) (zero : f Tᶜ = 0) :
    let q := monomial F D + monomial F T * f
    weight q = 2^Dᶜ.card + tally Tᶜ f ∧
      weight q + weight (q - monomial F T) + 2 = 2 * 2^Dᶜ.card + 2^Tᶜ.card := by
  let q := monomial F D + monomial F T * f
  have line (x) : present (q x) = present (monomial F D x) +
        (if T ⊆ x then present (f x) else 0) ∧
      present (q x) + present ((q - monomial F T) x) + 2 * present (monomial F univ x) =
        2 * present (monomial F D x) + present (monomial F T x) := by
    have e : univ ⊆ x ↔ D ⊆ x ∧ T ⊆ x := by rw [← all,union_subset_iff]
    by_cases v : T ⊆ x
    · by_cases d : D ⊆ x
      · have full := eq_univ_of_forall (fun i => (e.mpr ⟨d,v⟩) (mem_univ i))
        have a : f x = 0 := by rw [use x,full,univ_inter,zero]
        simp only [q,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,monomial,e,d,v,a]
        decide
      rcases ind x with a|a <;>
        simp only [q,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,monomial,e,d,v,a] <;> decide
    by_cases h : D ⊆ x <;> simp [q,monomial,e,v,present,h]
  have a := sum_congr (s₁ := univ) rfl (fun x _ => (line x).1)
  have b := sum_congr (s₁ := univ) rfl (fun x _ => (line x).2)
  simpa only [sum_add_distrib,← mul_sum,present_sum,monomial_weight,unused_tally use,
    compl_univ,card_empty,pow_zero,mul_one] using And.intro a b

theorem cubic_pair (high : 2 ≤ k) (sz : T.card+(k+1) = D.card) (out : ¬T ⊆ D)
    (all : D ∪ T = univ) (bound : 2^Dᶜ.card + 2^(Dᶜ.card+k) ≤ B+1) :
    Separates D T B := by
  have a : Tᶜ.card = Dᶜ.card+k+1 := by
    have := card_le_univ D
    rw [card_compl,card_compl]
    omega
  obtain ⟨f,c,use,ind,e,t⟩ := off_by_one Tᶜ (card_pos.mp (by omega))
  let q := monomial F D + monomial F T * f
  have w := cubic_volume all use ind e
  change weight q = _ ∧ weight q + weight (q - monomial F T) + 2 = _ at w
  rw [a,Nat.add_sub_cancel] at t
  rw [a,pow_succ] at w
  have zero : coefficient (monomial F T * f) D = 0 := by
    rw [coefficient,sum_eq_zero,mul_zero]
    intro x hx
    have n : ¬T ⊆ x := fun v => out (v.trans (mem_powerset.mp hx))
    simp [monomial,n]
  have cq : Cost q D.card :=
    (monomial_cost F D).add (((monomial_cost F T).mul c).mono (by omega))
  have ne : T ≠ D := fun he => out he.subset
  have lead : coefficient q D = 1 := by simp [q,coefficient_add,coefficient_monomial,zero]
  refine ⟨q,q - monomial F T,⟨cq.degree,lead,by omega⟩,
    ⟨(cq.sub ((monomial_cost F T).mono (by omega))).degree,
      by simp [coefficient_sub,lead,coefficient_monomial,ne],by omega⟩,?_,
    fun S n => by simp [coefficient_sub,coefficient_monomial,n]⟩
  have o : q univ = 1 := by simp [q,monomial,show f univ = 0 by rw [use univ,univ_inter,e]]
  intro eq
  have m : univ ∈ models q := mem_filter.mpr ⟨mem_univ _,by rw [o]; decide⟩
  rw [eq] at m
  exact (mem_filter.mp m).2 (by simp [o,monomial])

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
