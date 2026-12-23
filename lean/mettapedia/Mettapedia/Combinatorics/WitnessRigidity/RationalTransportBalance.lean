import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportFlow

/-!
# Signed transfers are characterized by one equation per component
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical

variable {E Z : Type*} [Fintype E] [Fintype Z] {a b : E → Z} {u : E → ℝ}

def balance (f : Z → Z) (v : Z → ℝ) (t : Z) :=
  ∑ z, if f z = t then v z else 0

theorem balance_net (a b : E → Z) (u : E → ℝ) (f : Z → Z) (t : Z) :
    balance f (net a b u) t =
      ∑ e, u e * (unitAt (f (a e)) t - unitAt (f (b e)) t) := by
  have h (z : Z) (r : ℝ) : (if f z = t then r else 0) = unitAt (f z) t * r := by
    simp [unitAt,ite_mul]
  simp only [balance,h,net,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have step (x : Z) : ∑ z, unitAt (f z) t * (u e * unitAt x z) =
      u e * unitAt (f x) t := by
    rw [sum_eq_single x]
    · simp [unitAt,mul_comm]
    · intro z _ hne
      simp [unitAt,Ne.symm hne]
    · simp
  simp only [mul_sub,sum_sub_distrib,step]

theorem balance_zero {d : E → ℝ} (hd : Uses u d) (t : Z) :
    balance (label a b u) (net a b d) t = 0 := by
  rw [balance_net]
  refine sum_eq_zero fun e _ => ?_
  by_cases h : u e = 0
  · rw [hd e h,zero_mul]
  rw [linked h,sub_self,mul_zero]

theorem routes_iff (v : Z → ℝ) :
    Routes a b u v ↔ ∀ t, balance (label a b u) v t = 0 := by
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact balance_zero hd
  intro h
  have hh := route_sum univ (fun z => (route_label a b u z).scale (v z))
  have he : ∑ z, v z • (unitAt z - unitAt (label a b u z)) = v := by
    funext t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mul_sub,sum_sub_distrib]
    have ht := h t
    simp only [balance] at ht
    simp [unitAt,mul_ite,ht]
  rwa [he] at hh

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
