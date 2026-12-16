import Mathlib.Data.Nat.Choose.Vandermonde
import Mettapedia.Combinatorics.WitnessRigidity.ObservationBits

/-!
# A signed interpolation identity on one Hamming layer

Use every k-set in a fixed (k+d−1)-set once. If the binomial
coefficients of k of orders 1 through d−1 vanish in the field,
these evaluations sum to evaluation at the origin on all polynomials
of degree below d. The coefficients in the certificate are units,
even when the full layer has cardinality zero in the field.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {X ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {p : X → Finset ι} {d k r : ℕ}

def InitialZeros (K : Type*) [Field K] (k d : ℕ) :=
  ∀ r, 0 < r → r < d → (k.choose r : K) = 0

theorem InitialZeros.one (h : InitialZeros K k d) {t : ℕ} (ht : t < d) :
    ((k+t).choose k : K) = 1 := by
  rw [Nat.choose_symm_add,Nat.add_choose_eq,Nat.cast_sum,
    Finset.sum_eq_single (0,t)]
  · simp
  · intro ij hij ne
    have e := mem_antidiagonal.mp hij
    have p : 0 < ij.1 := by
      by_contra! hz
      exact ne (Prod.ext (by simp; omega) (by simp; omega))
    rw [Nat.cast_mul,h ij.1 p (by omega),zero_mul]
  · simp

def layerDifference (K : Type*) [Field K] (A : Finset ι) (k : ℕ) (s : Finset ι) : K :=
  (if s ∈ A.powersetCard k then 1 else 0) - (if s = ∅ then 1 else 0)

omit [Fintype ι] in
theorem layerDifference_origin (A : Finset ι) (hk : k ≠ 0) :
    layerDifference K A k ∅ = -1 := by
  simp [layerDifference,mem_powersetCard,hk.symm]

theorem layerDifference_face (A S : Finset ι) (k : ℕ) :
    face (layerDifference K A k) S ∅ = ((A \ S).card.choose k : K) - 1 := by
  unfold face layerDifference
  rw [sum_sub_distrib,sum_boole,sum_boole]
  have e : ((univ.filter fun s : Finset ι => s ∩ S = ∅).filter fun s => s ∈ A.powersetCard k) =
      (A \ S).powersetCard k := by
    ext x
    simp [mem_powersetCard,subset_sdiff,disjoint_iff_inter_eq_empty,and_assoc,and_left_comm]
  have b : ((univ.filter fun s : Finset ι => s ∩ S = ∅).filter fun s => s = ∅) =
      {∅} := by ext; simp; grind
  rw [e,card_powersetCard,b,card_singleton,Nat.cast_one]

theorem InitialZeros.certificate (h : InitialZeros K k d) {A : Finset ι}
    (ha : A.card + 1 = k + d) : Vanishes (layerDifference K A k) d := by
  intro S hs
  have b := card_le_card (inter_subset_right (s₁ := A) (s₂ := S))
  have a := card_sdiff_add_card_inter A S
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show k ≤ (A \ S).card by omega)
  rw [layerDifference_face,ht,h.one (by omega),sub_self]

theorem InitialZeros.recover (h : InitialZeros K k d) {A : Finset ι}
    (ha : A.card + 1 = k + d) {g : Finset ι → K}
    (hg : DegreeLE g r) (hr : r < d) :
    ∑ s ∈ A.powersetCard k, g s = g ∅ := by
  have b := hg.cost _ _ (h.certificate ha) ∅ (by simp; omega)
  have e : ∑ s, layerDifference K A k s * g s = 0 := by simpa [face] using b
  simp only [layerDifference,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    ← sum_filter,filter_mem_eq_inter,univ_inter] at e
  simpa [sum_filter] using sub_eq_zero.mp e

theorem InitialZeros.hits (h : InitialZeros K k d) {A : Finset ι}
    (ha : A.card + 1 = k + d) {g : Finset ι → K}
    (hg : DegreeLE g r) (hr : r < d) (nz : g ∅ ≠ 0) :
    ∃ s ∈ A.powersetCard k, g s ≠ 0 := by
  by_contra! hz
  exact nz ((h.recover ha hg hr).symm.trans (sum_eq_zero hz))

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
