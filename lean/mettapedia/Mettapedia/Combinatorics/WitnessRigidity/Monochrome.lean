import Mettapedia.Combinatorics.WitnessRigidity.Triangles

/-!
# Exact graph partition functions from a minimum binary code

After eliminating the private path bits, a common factor cancels
from each triangle. A monochromatic triangle costs the square of
the equal-endpoint weight, a mixed one the square of the other
weight.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Binary

variable {V E : Type*} [DecidableEq V] {k : ℕ}
variable {R : Type*} [CommSemiring R] (G : Edges V E)

def triple (a b : R) (s x y : B) : R :=
  if s = x ∧ s = y then same a b ^ 2 else diff a b ^ 2

theorem triple_eq (a b : R) (s x y : B) :
    path a b (s+x) * (path a b (x+y) * path a b (s+y)) =
      same a b * triple a b s x y := by
  rcases dichotomy s with rfl|rfl <;> rcases dichotomy x with rfl|rfl <;>
    rcases dichotomy y with rfl|rfl <;>
    simp [path,unary,triple,show (1:B)+1 = 0 by decide] <;> ring

def Edges.factor (a b : R) (z : Finset (Option V)) (e : E) :=
  triple a b (bit B none z) (bit B (some (G.left e)) z) (bit B (some (G.right e)) z)

theorem Edges.triangle_factor (a b : R) (z : Finset (Option V)) (e : E) :
    (∏ j, path a b (G.triangle e j z)) = same a b * G.factor a b z e := by
  rw [Fintype.prod_option,Fintype.prod_bool]
  exact triple_eq _ _ _ _ _

variable [Fintype V] [Fintype E]

def Edges.score (a b : R) (z : Finset (Option V)) : R :=
  path a b (bit B none z) ^ 2 * ∏ e, G.factor a b z e

omit [Fintype V] in
theorem Edges.collapse (k : ℕ) (a b : R) (z : Finset (Option V)) :
    (∏ h, path a b (G.tests k h z)) =
      (same a b) ^ (Fintype.card E * k) * (G.score a b z) ^ k := by
  have he (r : Fin k) :
      (∏ h, path a b (G.tests k (r,h) z)) =
       (same a b) ^ Fintype.card E * G.score a b z := by
    rw [Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_bool]
    change (path a b (bit B none z) * path a b (bit B none z)) *
      (∏ e, ∏ j, path a b (G.triangle e j z)) = _
    simp_rw [G.triangle_factor]
    rw [prod_mul_distrib,prod_const,card_univ,score]
    ring
  rw [Fintype.prod_prod_type]
  simp_rw [he]
  rw [prod_const,card_univ,Fintype.card_fin,mul_pow,← pow_mul]

def Edges.summed (k : ℕ) (a b : R) : R :=
  ∑ z : Finset (Option V), directMass partner a b z * G.score a b z ^ k

theorem Edges.mass_eq [DecidableEq E] (k : ℕ) (a b : R) :
    partition (G.words k) (uniform a b) =
      (same a b) ^ (Fintype.card E * k) * G.summed k a b := by
  rw [weighted partner_linear (G.linear k),summed,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [G.collapse]
  ring

theorem direct_on (a b : R) (z : Finset (Option V)) (hz : none ∈ z) :
    directMass partner a b z = b*(a*b)^Fintype.card V := by
  have he (v : V) :
      unary a b (bit B (some v) z) * unary a b (partner v z) = a*b := by
    by_cases h : some v ∈ z <;>
      simp [unary,partner,bit,hz,h,show (1:B)+1 = 0 by decide,mul_comm]
  rw [directMass,Fintype.prod_sum_type,Fintype.prod_option]
  simp only [base]
  rw [mul_assoc,← prod_mul_distrib,prod_eq_pow_card (fun i _ => he i),card_univ]
  simp [unary,bit,hz]

end Binary

end Mettapedia.Combinatorics.WitnessRigidity
