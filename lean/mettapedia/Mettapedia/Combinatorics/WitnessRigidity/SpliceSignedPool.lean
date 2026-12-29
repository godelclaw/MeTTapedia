import Mettapedia.Combinatorics.WitnessRigidity.SpliceCover

/-!
# Coupling arbitrary equal-mass marginals without division
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section


variable {T C R : Type*} [Fintype C] [Fintype T] [CommRing R]

/-- Start with mass t at one point, then correct each marginal by
moving mass on the corresponding coordinate line. -/
def signedPool (b : T) (t : R) (w : C → T → R) (p : C → T) :=
  (if (fun _ => b) = p then t else 0) +
    ∑ c, ∑ x, ((if Function.update (fun _ => b) c x = p then w c x else 0) -
      (if (fun _ => b) = p then w c x else 0))

theorem signed_sum (b : T) (t : R) (w : C → T → R) (f : (C → T) → R) :
    (∑ p, signedPool b t w p * f p) = t * f (fun _ => b) +
      ∑ c, ∑ x, (w c x * f (Function.update (fun _ => b) c x) -
        w c x * f (fun _ => b)) := by
  simp only [signedPool,add_mul,sum_mul,sub_mul,sum_add_distrib,ite_mul,zero_mul]
  congr 1
  · simp
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [sum_sub_distrib]

theorem signed_mass (b : T) (t : R) (w : C → T → R) : ∑ p, signedPool b t w p = t := by
  simpa using signed_sum b t w (fun _ => 1)

theorem signed_coordinate {w : C → T → R} {t : R} (b : T) (c : C)
    (ht : ∑ x, w c x = t) (f : T → R) :
    (∑ p, signedPool b t w p * f (p c)) = ∑ x, w c x * f x := by
  rw [signed_sum (f := fun p => f (p c)),sum_eq_single c]
  · simp only [Function.update_self,sum_sub_distrib,← sum_mul,ht]
    ring
  · intro j _ hj
    simp [hj.symm]
  simp

theorem signed_marginal {w : C → T → R} {t : R} (b : T) (c : C)
    (ht : ∑ x, w c x = t) (y : T) :
    (∑ p, if p c = y then signedPool b t w p else 0) = w c y := by
  simpa [mul_ite] using signed_coordinate b c ht (fun x => if x = y then 1 else 0)

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
