import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceSum

/-!
# Homogeneous parts in a shared pool of gates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

theorem convolution (f g : MvPolynomial V R) (k : ℕ) :
    homogeneousComponent k (f*g) =
      ∑ i ∈ range (k+1), homogeneousComponent i f * homogeneousComponent (k-i) g := by
  ext d
  rw [coeff_homogeneousComponent,coeff_mul,coeff_sum]
  simp only [coeff_mul,coeff_homogeneousComponent,ite_mul,mul_ite,mul_zero,zero_mul]
  rw [sum_comm]
  by_cases hd : d.degree = k
  · rw [ite_eq_left hd]
    apply sum_congr rfl
    intro x hx
    have he := mem_antidiagonal.mp hx
    have ha : x.1.degree + x.2.degree = k := by rw [← map_add,he,hd]
    rw [sum_eq_single x.1.degree]
    · rw [ite_eq_left (by omega),ite_eq_left rfl]
    · intro i _ h
      simp only [ite_eq_right (Ne.symm h),ite_self]
    exact fun h => (h (mem_range.mpr (by omega))).elim
  rw [ite_eq_right hd]
  symm
  apply sum_eq_zero
  intro x hx
  have he := mem_antidiagonal.mp hx
  have ha : x.1.degree + x.2.degree = d.degree := by rw [← map_add,he]
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  split_ifs <;> first | rfl | omega

def parts (k : ℕ) (S : Set (MvPolynomial V R)) :=
  {p | ∃ f ∈ S, ∃ i ≤ k, p = homogeneousComponent i f}

theorem seen (hf : f ∈ S) (hi : n ≤ k) :
    homogeneousComponent n f ∈ parts k S := ⟨f,hf,n,hi,rfl⟩

theorem Gate.part (hg : Gate S f) (hi : n ≤ k) :
    Make (parts k S) {homogeneousComponent n f} (2*(k+1)+1) := by
  cases hg with
  | var i =>
    rw [homogeneousComponent_of_mem (isHomogeneous_X R i)]
    split
    · exact (Gate.var _).make.more (by omega)
    exact (Make.zero _).more (by omega)
  | const a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_C V a)]
    split
    · exact (Gate.const _).make.more (by omega)
    exact (Make.zero _).more (by omega)
  | add hf hg =>
    rw [map_add]
    exact (Gate.add (seen hf hi) (seen hg hi)).make.more (by omega)
  | @mul f g hf hg =>
    rw [convolution]
    have h := sum_budget (S := parts k S) (range (n+1)) (n := 1)
      (fun i => homogeneousComponent i f * homogeneousComponent (n-i) g)
      (fun i h => (Gate.mul (seen hf (by have := mem_range.mp h; omega))
        (seen hg (by omega))).make)
    rw [card_range,Nat.mul_comm] at h
    exact h.more (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
