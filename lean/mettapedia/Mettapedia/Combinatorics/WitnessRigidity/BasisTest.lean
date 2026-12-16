import Mettapedia.Combinatorics.WitnessRigidity.Projected

/-!
# Testing linear properties on Boolean polynomials

Restrict the inputs along any family of observations. A linear law
on the restricted table can be checked on the squarefree monomials
up to the degree bound. In particular a witness to an obstruction
can be given by a short interpolation rule.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f : Finset ι → K} {d : ℕ} {P : (J → K) → Prop} {p : J → Finset ι}

structure LinearLaw (P : (J → K) → Prop) : Prop where
  zero : P (fun _ => 0)
  add : ∀ {g h}, P g → P h → P (fun x => g x + h x)
  scale : ∀ c, ∀ {g}, P g → P (fun x => c * g x)

theorem LinearLaw.sum {U : Type*} {S : Finset U} {g : U → J → K}
    (l : LinearLaw P) (h : ∀ i ∈ S, P (g i)) : P (fun x => ∑ i ∈ S, g i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using l.zero
  | @insert i S hi ih =>
    simp_rw [sum_insert hi]
    exact l.add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem DegreeLE.test (h : DegreeLE f d) (p : J → Finset ι) (l : LinearLaw P)
    (basis : ∀ S : Finset ι, S.card ≤ d → P (fun x => monomial K S (p x))) :
    P (fun x => f (p x)) := by
  have v := WitnessRigidity.degree_iff.mp h
  have e : projected (twist f) univ = f := by
    funext x
    simp only [projected,inter_univ,signed,face_univ,twist,← mul_assoc,← mul_pow,
      neg_mul_neg,one_mul,one_pow]
  rw [← e,funext (projected_expansion (twist f) univ)]
  apply l.sum
  intro T _
  by_cases ht : T.card ≤ d
  · exact l.scale _ (basis T ht)
  have hz := v (univ \ T) (by rw [card_sdiff_of_subset (subset_univ _),card_univ]
                              have := card_le_univ T
                              omega)
  simpa only [hz,mul_zero,zero_mul] using l.zero

theorem LinearForm.test (h : LinearForm f) (p : J → Finset ι) (l : LinearLaw P)
    (one : P (fun _ => 1)) (bits : ∀ i, P (fun x => WitnessRigidity.bit K i (p x))) :
    P (fun x => f (p x)) := by
  apply h.cost.degree.test p l
  intro S hs
  rcases Nat.eq_zero_or_pos S.card with e|e
  · rw [card_eq_zero.mp e]
    simpa [monomial] using one
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  simp_rw [monomial_eq,prod_singleton]
  exact bits _

theorem DegreeLE.test_two (h : DegreeLE f 2) (p : J → Finset ι) (l : LinearLaw P)
    (one : P (fun _ => 1)) (bits : ∀ i, P (fun x => WitnessRigidity.bit K i (p x)))
    (pairs : ∀ i j, P (fun x => WitnessRigidity.bit K i (p x) * bit K j (p x))) :
    P (fun x => f (p x)) := by
  apply h.test p l
  intro S hs
  rcases Nat.eq_zero_or_pos S.card with e|e
  · rw [card_eq_zero.mp e]
    simpa [monomial] using one
  by_cases w : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp w
    simp_rw [monomial_eq,prod_singleton]
    exact bits _
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
  simp_rw [monomial_eq,prod_pair ne]
  exact pairs _ _

end Mettapedia.Combinatorics.WitnessRigidity
