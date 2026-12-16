import Mettapedia.Combinatorics.WitnessRigidity.Paths
import Mettapedia.Combinatorics.WitnessRigidity.Partition

/-!
# Eliminating all private path bits

The series operation has two weights. Equal endpoints contribute
a²+b², while different endpoints contribute 2ab. The identity
is over a commutative semiring and can be iterated independently
of how the tests share message bits.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Binary

variable {I J H : Type*} [Fintype I] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]
variable {d : J → Finset I → B} {t : H → Finset I → B}
variable {R : Type*} [CommSemiring R]

def uniform (a b : R) (_ : I) (x : F) := if x = 1 then b else a

def unary (a b : R) (x : B) : R := if x = 1 then b else a

def same (a b : R) := a^2 + b^2
def diff (a b : R) := 2*a*b

def path (a b : R) := unary (same a b) (diff a b)

theorem path_eq (a b : R) (x : B) :
    unary a b 1 * unary a b (1+x) + unary a b 0 * unary a b (0+x) = path a b x := by
  rcases dichotomy x with rfl|rfl <;>
    simp [path,unary,same,diff,show (1:B)+1 = 0 by decide] <;> ring

omit [DecidableEq I] [DecidableEq H] in
theorem split_sum (f : Finset (I ⊕ H) → R) :
    ∑ z, f z = ∑ x : Finset I, ∑ y : Finset H, f (x.disjSum y) := by
  let e : (Finset I × Finset H) ≃ Finset (I ⊕ H) := {
    toFun := fun p => p.1.disjSum p.2
    invFun := fun z => (z.toLeft,z.toRight)
    left_inv := fun _ => by simp
    right_inv := fun z => by ext (_|_) <;> simp
  }
  have hh := Fintype.sum_equiv e (fun p => f (p.1.disjSum p.2)) f (fun _ => rfl)
  rw [Fintype.sum_prod_type] at hh
  exact hh.symm

def directMass (d : J → Finset I → B) (a b : R) (x : Finset I) : R :=
  ∏ i, unary a b (base d x i)

theorem expanded_mass (d : J → Finset I → B) (t : H → Finset I → B)
    (a b : R) (x : Finset I) (u : Finset H) :
    mass (uniform a b) (expand d t (x.disjSum u)) =
      directMass d a b x * ∏ h, unary a b (bit B h u) * unary a b (bit B h u + t h x) := by
  have he (j) : uniform a b j (bit F j (expand d t (x.disjSum u))) =
      unary a b (row d t (x.disjSum u) j) := by
    rcases dichotomy (row d t (x.disjSum u) j) with hh|hh <;>
      simp [uniform,expand,bit,hh,unary]
  unfold mass
  simp_rw [he]
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type,directMass]
  simp only [row,toLeft_disjSum,toRight_disjSum,Fintype.prod_bool]
  congr 1
  apply prod_congr rfl
  intro i _
  exact mul_comm _ _

omit [Fintype I] [DecidableEq I] in
theorem eliminate (t : H → Finset I → B) (a b : R) (x : Finset I) :
    (∑ u : Finset H, ∏ h, unary a b (bit B h u) * unary a b (bit B h u + t h x)) =
      ∏ h, path a b (t h x) := by
  let w (h : H) (v : F) := let y : B := if v = 1 then 1 else 0
    unary a b y * unary a b (y + t h x)
  have he (u : Finset H) (h : H) : w h (bit F h u) =
      unary a b (bit B h u) * unary a b (bit B h u + t h x) := by
    by_cases hn : h ∈ u <;> simp [bit,w,hn]
  have h := localMass_total univ w
  rw [powerset_univ] at h
  simp only [localMass,he] at h
  rw [h]
  apply prod_congr rfl
  intro i _
  simpa [w] using path_eq a b (t i x)

theorem weighted (hd : ∀ j, LinearForm (d j)) (ht : ∀ h, LinearForm (t h)) (a b : R) :
    partition (codewords (expand d t)) (uniform a b) =
      ∑ x : Finset I, directMass d a b x * ∏ h, path a b (t h x) := by
  rw [partition,codewords,sum_image (systematic hd ht).injective.injOn,split_sum]
  simp_rw [expanded_mass,← mul_sum,eliminate]

end Binary

end Mettapedia.Combinatorics.WitnessRigidity
