import Mettapedia.Combinatorics.WitnessRigidity.BooleanSlicePin

/-!
# Partial Boolean reduction on a set of variables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

def Reduced (t : Finset V) (L : MvPolynomial V R →+ MvPolynomial V R) :=
  (∀ (d : V →₀ ℕ) (a : R), L (monomial d a) = term t d a) ∧
  ∀ (f : MvPolynomial V R) (n : ℕ), Cost f n → Cost (L f) (2^t.card*(n+9)-9)

theorem exists_reduce (t : Finset V) : ∃ L : MvPolynomial V R →+ MvPolynomial V R,
    Reduced t L := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨AddMonoidHom.id _,?_,?_⟩
    · intro d a
      simp only [AddMonoidHom.id_apply,monomial_eq,term,Finsupp.prod,power,notMem_empty,
        ite_false]
    intro f n h
    simpa using h
  | @insert i t hi ih =>
    obtain ⟨L,hl,hc⟩ := ih
    refine ⟨(interpolate i).comp L,?_,?_⟩
    · intro d a
      rw [AddMonoidHom.comp_apply,hl,step_term]
    intro f n h
    have hh := Cost.interpolate (hc f n h) i
    rw [card_insert_of_notMem hi,pow_succ,mul_comm (2^t.card),mul_assoc,two_mul]
    have hn : n+9 ≤ 2^t.card*(n+9) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    exact Make.more hh (by omega)

def reduce (t : Finset V) : MvPolynomial V R →+ MvPolynomial V R :=
  (exists_reduce t).choose

theorem reduce_term (t : Finset V) (d : V →₀ ℕ) (a : R) :
    reduce t (monomial d a) = term t d a :=
  (exists_reduce t).choose_spec.1 d a

theorem Cost.reduce (h : Cost f n) (t : Finset V) :
    Cost (BooleanSlice.reduce t f) (2^t.card*(n+9)-9) :=
  (exists_reduce t).choose_spec.2 f n h

def repeats (d : V →₀ ℕ) : Finset V := d.support.filter (fun i => 1 < d i)

theorem locality (d : V →₀ ℕ) (a : R) (t : Finset V) :
    term t d a = term (t ∩ repeats d) d a := by
  unfold term
  congr 1
  apply prod_congr rfl
  intro i hi
  by_cases hh : 1 < d i
  · have hm : i ∈ repeats d := mem_filter.mpr ⟨hi,hh⟩
    simp [power,hm]
  have he : d i = 1 := by have := Finsupp.mem_support_iff.mp hi; omega
  simp [power,he]

theorem term_homogeneous (d : V →₀ ℕ) (a : R) (t : Finset V) :
    (term t d a).IsHomogeneous (∑ i ∈ d.support, power t d i) :=
  (IsHomogeneous.prod _ _ _ (fun i _ => by
    simpa only [one_mul] using (isHomogeneous_X R i).pow (power t d i))).C_mul _

theorem above (d : V →₀ ℕ) (a : R) (t : Finset V) (h : k < d.support.card) :
    homogeneousComponent k (term t d a) = 0 := by
  rw [homogeneousComponent_of_mem (term_homogeneous d a t),ite_eq_right]
  apply ne_of_lt
  refine lt_of_lt_of_le h ?_
  simpa using sum_le_sum (s := d.support) (fun i hi =>
    show 1 ≤ power t d i from Nat.one_le_iff_ne_zero.mpr (power_pos t hi))

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
