import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceCylinder
import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalRadius

/-!
# A common set of variables and an exceptional set per monomial
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

theorem bill_extend (F : Visible V) (u : Finset V) :
    bill (extend F u) ≤ bill F * 2^u.card := by
  let A := univ.filter (fun t => coefficient F t ≠ 0)
  rw [bill,bill,sum_mul,← sum_fiberwise A (fun r => r ∪ u),sum_filter]
  apply sum_le_sum
  intro t _
  split
  · rename_i h
    rw [coefficient_extend,merge] at h
    obtain ⟨r,hr,hc⟩ := exists_ne_zero_of_sum_ne_zero h
    have he := (mem_filter.mp hr).2
    have hm : r ∈ A.filter (fun r => r ∪ u = t) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,he⟩
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hm)
    rw [← pow_add,← he]
    exact Nat.pow_le_pow_right (by decide) (card_union_le _ _)
  exact Nat.zero_le _

def ball (n r : ℕ) := ∑ j ∈ range (r+1), n.choose j * 2^j

theorem bill_radius (k : ℕ) :
    bill (radius k : Visible V) ≤ ball (Fintype.card V) k := by
  apply (bill_width (lower_radius _)).trans
  have he : width (radius k : Visible V) 3 =
      ∑ t : Finset V, if t.card ≤ k then 2^t.card else 0 := by
    rw [← sum_filter]
    rw [sum_subtype _ (p := radius k) (fun s => by simp [radius])]
    rfl
  have hh := sum_powerset_apply_card (x := (univ : Finset V))
    (fun j => if j ≤ k then 2^j else 0 : ℕ → ℕ)
  rw [powerset_univ,card_univ] at hh
  simp only [nsmul_eq_mul,mul_ite,mul_zero] at hh
  rw [he,hh,← sum_filter]
  apply sum_le_sum_of_subset
  intro i hi
  exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hi).2)

def budget (v k n r a : ℕ) := (ball v r * 2^a * (n+9) + 1) * fee k

/-- After setting aside any common set u, some small-support term must
repeat more than r variables outside u. -/
theorem beyond {P : MvPolynomial (V × V) R} (h : Correct P) (hc : Cost P n)
    (u : Finset (V × V)) (r : ℕ)
    (hl : ¬ Cost (permanent V R)
      (budget (Fintype.card (V × V)) (Fintype.card V) n r u.card)) :
    ∃ d ∈ P.support, d.support.card ≤ Fintype.card V ∧ r < (repeats d \ u).card := by
  have hh : ¬ Cost (permanent V R)
      (price (extend (radius r) u) (Fintype.card V) n) := by
    intro ht
    apply hl
    have h₁ := (bill_extend (radius r) u).trans (Nat.mul_le_mul_right _ (bill_radius _))
    exact Make.more ht (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ h₁) _))
  obtain ⟨d,hd,hs,hr⟩ := forces h hc (lower_extend (lower_radius r) u) hh
  exact ⟨d,hd,hs,lt_of_not_ge hr⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
