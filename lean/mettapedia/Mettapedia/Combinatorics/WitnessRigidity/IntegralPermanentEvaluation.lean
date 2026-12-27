import Mettapedia.Combinatorics.WitnessRigidity.FrameCountThreshold

/-!
# From tensor entries to evaluations on entire matrices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanent
open Finset FrameCount
open scoped Classical

variable {n : ℕ} {T : Type*} [Fintype T]

noncomputable section

abbrev Vec (n : ℕ) (R : Type*) := Fin n → R
abbrev Array2 (n : ℕ) (R : Type*) := Fin n → Fin n → R

variable {R : Type*} [CommRing R]

def Formula (d : R) (c : T → R) (A : T → Array2 n R) :=
  ∀ u : Fin n → Fin n, ∑ t, c t * ∏ i, A t i (u i) =
    if Function.Bijective u then d else 0

def Decomposition (d : R) (n r : ℕ) :=
  ∃ (c : Fin r → R) (A : Fin r → Array2 n R), Formula d c A

def form (a : Vec n R) : Vec n R →ₗ[R] R :=
  ∑ j : Fin n, a j • (LinearMap.proj j : Vec n R →ₗ[R] R)

theorem form_apply (a x : Vec n R) : form a x = ∑ j, a j * x j := by
  simp [form,LinearMap.sum_apply]

theorem evaluate (a x : Array2 n R) :
    ∏ i, form (a i) (x i) = ∑ u : Fin n → Fin n, ∏ i, a i (u i) * x i (u i) := by
  simp_rw [form_apply]
  exact Fintype.prod_sum (fun i j => a i j * x i j)

theorem expansion {c : T → R} {A : T → Array2 n R} {d : R} (h : Formula d c A)
    (x : Array2 n R) :
    ∑ t, c t * ∏ i, form (A t i) (x i) =
      d * ∑ u : Equiv.Perm (Fin n), ∏ i, x i (u i) := by
  simp_rw [evaluate,mul_sum,prod_mul_distrib,← mul_assoc]
  rw [sum_comm]
  unfold Formula at h
  simp_rw [← sum_mul,h,ite_mul,zero_mul]
  rw [← sum_filter]
  symm
  apply sum_bij (fun (u : Equiv.Perm (Fin n)) _ => (u : Fin n → Fin n))
  · exact fun u _ => mem_filter.mpr ⟨mem_univ _,u.bijective⟩
  · intro u _ v _ e
    exact Equiv.ext (congrFun e)
  · intro u a
    exact ⟨Equiv.ofBijective u (mem_filter.mp a).2,mem_univ _,rfl⟩
  exact fun _ _ => rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralPermanent
