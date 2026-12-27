import Mettapedia.Combinatorics.WitnessRigidity.IdealLossProfiles
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Universal upper bounds and equality at the generic systematic array
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V Y D R : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [CommRing R] {h t p r : ℕ} {q : ℕ → ℕ} {n k : ℕ} {f : ℕ → ℕ}

theorem combined (d : ℕ) (fit : Matches t f q) :
    total t d f + total t d q = (2*t+d).choose t := by
  rw [total,total,← Finset.sum_add_distrib,add_comm (2*t),Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun i => d.choose i * (2*t).choose (t-i))
    (t+1))
  refine sum_congr rfl fun i _ => ?_
  rw [← Nat.mul_add,fit i.val (Nat.le_of_lt_succ i.isLt)]

variable [Fintype Y] [DecidableEq Y]

theorem upper (B : D → Y → K) (m : Fintype.card V = 2*t)
    (n : Fintype.card Y = 2*t+Fintype.card D) (ch : (p : K) = 0)
    (cert : Certified K V t p q) (fit : Matches t f q) :
    (matrix t B).rank ≤ total t (Fintype.card D) f := by
  have loss := bound B m n ch cert
  rw [n,← combined _ fit] at loss
  exact Nat.le_of_add_le_add_right loss

omit [Fintype V] in
theorem lift_cert {F : Type*} [Field F] [Algebra K F] (cert : Certified K V t p q) :
    Certified F V t p q := by
  intro i hi
  obtain ⟨v,a,unit⟩ := cert i hi
  let g := algebraMap K F
  refine ⟨v,fun j x => g (a j x),?_⟩
  rw [← map_minor]
  exact unit.map g.mapMatrix

theorem attained (D : Type*) [Fintype D] [DecidableEq D]
    (m : Fintype.card V = 2*t) (ch : (p : K) = 0) (cert : Certified K V t p q)
    (fit : Matches t f q) (good : SquarePair.Profile K V t f) :
    (matrix t (systematic (generic K (D := D) (V := V)))).rank =
      total t (Fintype.card D) f := by
  have chF : (p : FieldOf K D V) = 0 := by
    simpa using congrArg (algebraMap K (FieldOf K D V)) ch
  exact le_antisymm (upper _ m (by rw [Fintype.card_sum,m]) chF (lift_cert cert) fit)
    (cumulative D m good)

end Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
