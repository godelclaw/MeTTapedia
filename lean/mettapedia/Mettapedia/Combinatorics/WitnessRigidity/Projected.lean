import Mettapedia.Combinatorics.WitnessRigidity.AffineLift
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Degree of a projected signed table

Changing signs by parity after projection onto s coordinates lowers
the degree bound to s minus the order, in any characteristic. This
also identifies degree with the order lost by multiplication.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}

variable {S : Finset ι} {m d : ℕ}

theorem signed_expansion (f : Finset ι → K) (S z : Finset ι) :
    signed f S z = ∑ T ∈ z.powerset, (-1:K)^T.card * face f (S \ T) ∅ := by
  induction z using Finset.induction_on generalizing S with
  | empty => simp
  | @insert i z hi ih =>
    rw [signed_insert f hi,ih,ih,sum_powerset_insert hi,sub_eq_add_neg,← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro T ht
    have hiT := notMem_mono (mem_powerset.mp ht) hi
    have e : S \ insert i T = S.erase i \ T := by
      ext a
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [e,card_insert_of_notMem hiT,pow_succ]
    ring

theorem Cost.constant (a : K) : Cost (fun _ : Finset ι => a) 0 := by
  intro u m h
  simpa only [Nat.sub_zero,mul_comm a] using h.scale a

theorem Cost.add (a : Cost g d) (b : Cost h d) : Cost (fun x => g x + h x) d := by
  have n := (Cost.constant (ι := ι) (0:K)).mono (Nat.zero_le d)
  simpa using a.sub (n.sub b)

theorem Cost.sum {J : Type*} (U : Finset J) {p : J → Finset ι → K}
    (h : ∀ i ∈ U, Cost (p i) d) : Cost (fun x => ∑ i ∈ U, p i x) d := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using (Cost.constant (ι := ι) (0:K)).mono (Nat.zero_le d)
  | @insert i U hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The basis function for a squarefree monomial. -/
def monomial (K : Type*) [Field K] (T x : Finset ι) : K := if T ⊆ x then 1 else 0

omit [Fintype ι] in
theorem monomial_eq (K : Type*) [Field K] (T x : Finset ι) :
    monomial K T x = ∏ i ∈ T, bit K i x := by
  by_cases h : T ⊆ x
  · rw [monomial,ite_eq_left h]
    exact (prod_eq_one (fun i hi => by simp [bit,h hi])).symm
  obtain ⟨i,hi,hx⟩ := not_subset.mp h
  rw [monomial,ite_eq_right h]
  exact (prod_eq_zero hi (by simp [bit,hx])).symm

theorem monomial_cost (K : Type*) [Field K] (T : Finset ι) :
    Cost (monomial K T) T.card := by
  rw [funext (monomial_eq K T)]
  simpa using Cost.prod T (c := fun _ => 1) (g := bit K)
    (fun i _ => (LinearForm.bit K i).cost)

/-- Extend the parity-adjusted marginal by ignoring coordinates outside S. -/
def projected (f : Finset ι → K) (S z : Finset ι) : K := signed f S (z ∩ S)

theorem projected_expansion (f : Finset ι → K) (S z : Finset ι) :
    projected f S z = ∑ T ∈ S.powerset,
      ((-1:K)^T.card * face f (S \ T) ∅) * monomial K T z := by
  have e : (z ∩ S).powerset = S.powerset.filter fun T => T ⊆ z := by
    ext T
    simp [subset_inter_iff,and_comm]
  rw [projected,signed_expansion,e,sum_filter]
  exact sum_congr rfl fun T _ => by simp [monomial]

theorem Vanishes.projected_cost (hf : Vanishes f m) (S : Finset ι) :
    Cost (projected f S) (S.card-m) := by
  rw [funext (projected_expansion f S)]
  apply Cost.sum S.powerset
  intro T ht
  by_cases h : T.card ≤ S.card - m
  · exact ((Cost.constant _).mul (monomial_cost K T)).mono (by omega)
  have := card_le_card (mem_powerset.mp ht)
  have e := hf (S \ T) (by rw [card_sdiff_of_subset (mem_powerset.mp ht)]; omega)
  simpa only [e,mul_zero,zero_mul] using
    (Cost.constant (ι := ι) (0:K)).mono (Nat.zero_le (S.card-m))

theorem DegreeLE.cost (hf : DegreeLE f d) : Cost f d := by
  have e : projected (twist f) univ = f := by
    funext x
    simp only [projected,inter_univ,signed,face_univ,twist,← mul_assoc,← mul_pow,
      neg_mul_neg,one_mul,one_pow]
  simpa only [e] using ((degree_iff.mp hf).projected_cost univ).mono
    (show (univ : Finset ι).card - (Fintype.card ι - d) ≤ d by rw [card_univ]; omega)

theorem cost_iff : Cost f d ↔ DegreeLE f d := ⟨Cost.degree,DegreeLE.cost⟩

theorem face_projected (f : Finset ι → K) (S : Finset ι) :
    face f S = alternatingOn S (projected f S) := by
  funext x
  by_cases hx : x ⊆ S
  · simp only [alternatingOn,ite_eq_left hx,projected,inter_eq_left.mpr hx,
      signed,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow]
  · rw [face_zero_outside f hx,alternatingOn,ite_eq_right hx]

end Mettapedia.Combinatorics.WitnessRigidity
