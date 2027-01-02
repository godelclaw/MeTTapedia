import Mettapedia.Combinatorics.WitnessRigidity.PowerElementaryShape

/-!
# Counting possible power sites over any commutative ring

A high exponent determines its site uniquely. For a squarefree
exponent, every occupied site contributes when the power is one.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
open Finset PrefixRank
open scoped Classical

variable {n m q k r : ℕ}

open MvPolynomial
variable (K : Type*) [CommRing K]

noncomputable def target (n k r : ℕ) : MvPolynomial (Fin n) K :=
  esymm (Fin n) K k * psum (Fin n) K r

theorem symmetric (n k r : ℕ) : IsSymmetric (target K n k r) := by
  intro σ
  rw [target, map_mul, esymm_isSymmetric _ _ k σ, psum_isSymmetric _ _ r σ]

theorem coeff_site (k r : ℕ) (j : Fin n) (t : Fin n →₀ ℕ) :
    (esymm (Fin n) K k * X j ^ r).coeff t =
      if mass t = k+r ∧ Fits r t j then 1 else 0 := by
  rw [esymm_eq_sum_monomial, X_pow_eq_monomial, sum_mul, coeff_sum]
  simp only [monomial_mul_monomial, one_mul, coeff_monomial]
  change (∑ S ∈ powersetCard k univ, if mark r j S = t then (1 : K) else 0) = _
  simp only [mark_eq_iff]
  by_cases h : Fits r t j
  · have hc : mass t = (recover r j t).card + r := by
      conv => lhs; rw [← mark_recover h]
      exact mass_mark j _
    simp [h,hc]
  · simp [h]

theorem coeff_sum_sites (k r : ℕ) (t : Fin n →₀ ℕ) :
    (target K n k r).coeff t = if mass t = k+r then
      (∑ j, if Fits r t j then 1 else 0) else 0 := by
  rw [target,psum,mul_sum,coeff_sum]
  by_cases h : mass t = k+r <;> simp [coeff_site,h]

theorem count_plain {e : Fin n → ℕ} (p : Plain e) (hr : 0 < r) :
    (∑ j, if Fits r e j then (1 : K) else 0) =
      if r = 1 then (mass e : K) else 0 := by
  by_cases h : r = 1
  · subst r
    rw [ite_eq_left rfl,mass,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    have hi := p i
    rcases (show e i = 0 ∨ e i = 1 by omega) with z|z
    · simp [Fits,z]
    · have h : Fits 1 e i := ⟨Or.inl z,fun j _ => p j⟩
      simp [h,z]
  · have ne (i : Fin n) : ¬ Fits r e i := by
      intro hi
      have := hi.1
      have := p i
      omega
    simp [ne,h]

theorem count_high {e : Fin n → ℕ} (p : High r e) :
    (∑ j, if Fits r e j then (1 : K) else 0) = 1 := by
  obtain ⟨j,hj,big⟩ := p
  have eq (i : Fin n) : Fits r e i ↔ i = j := by
    refine ⟨fun h => ?_,by rintro rfl; exact hj⟩
    exact by_contra fun ne => big.not_ge (h.2 j (Ne.symm ne))
  simp [eq]

theorem count_other {e : Fin n → ℕ} (p : ¬ Plain e) (h : ¬ High r e) :
    (∑ j, if Fits r e j then (1 : K) else 0) = 0 := by
  have ne (i : Fin n) : ¬ Fits r e i := by
    intro hi
    apply p
    intro j
    by_cases hj : j = i
    · subst j
      exact le_of_not_gt fun lt => h ⟨i,hi,lt⟩
    · exact hi.2 j hj
  simp [ne]

theorem coeff_target (k : ℕ) (hr : 0 < r) (t : Fin n →₀ ℕ) :
    (target K n k r).coeff t =
      if mass t = k+r then
        if High r t then 1 else if Plain t ∧ r = 1 then ((k+1 : ℕ) : K) else 0
      else 0 := by
  rw [coeff_sum_sites]
  split
  next hm =>
    by_cases h : High r t
    · simp [h,count_high K h]
    by_cases hp : Plain t
    · rw [count_plain K hp hr]
      rw [ite_eq_right h]
      by_cases he : r = 1 <;> simp [hp,hm,he]
    · simp [hp,h,count_other K hp h]
  · rfl

theorem box (n k r : ℕ) : InBox (r+1) (target K n k r) := by
  intro t nz i
  by_contra! h
  have ne (j : Fin n) : ¬ Fits r t j := fun hj => h.not_ge (hj.bound i)
  apply nz
  simp [coeff_sum_sites,ne]

end Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
