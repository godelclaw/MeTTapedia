import MettapediaFourColor.FiveCylinderGeometry

/-!
# Two-track parity transport on five-column cylinders

The two centres in each alternate row are separated. Each track changes
only its two ends; the intermediate boundary values cancel in pairs.
-/
namespace FourColor.FiveCylinder
open Fin.NatCast
open CylinderDarts EulerianSphere FanHoleSite FanHoleStar
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def phase (j : ℕ) : Column := -(↑j : Column)
theorem phase_succ (j : ℕ) : phase (j+1) = phase j - 1 := by
  simp [phase,Nat.cast_add,Nat.cast_one,neg_add,sub_eq_add_neg,add_comm]

def portRow (n : ℕ) (j : Fin (n+2)) : Row (2*n+1) := ⟨2*j.val,by omega⟩
def band (n : ℕ) (j : Fin (n+1)) : Band (2*n+1) := ⟨2*j.val+1,by omega⟩
theorem band_positive (n : ℕ) (j : Fin (n+1)) : (band n j).val ≠ 0 := by simp [band]
def port (n : ℕ) (j : Fin (n+2)) (b : Bool) : Vertex (2*n+1) Column :=
  .inl (portRow n j, phase j.val + if b then 1 else 0)

def transportSite (n : ℕ) (j : Fin (n+1)) (b : Bool) : Site (R (2*n+1)) :=
  if b then innerSite (2*n+1) cycle 0 no_fixed cyclic no_two
    (band n j) (band_positive n j) (phase j.val+1) 2
  else innerSite (2*n+1) cycle 0 no_fixed cyclic no_two
    (band n j) (band_positive n j) (phase j.val-1) 5

theorem transport_hub (n : ℕ) (j : Fin (n+1)) (b : Bool) :
    (transportSite n j b).hub =
      .inl (lower (band n j),phase j.val + if b then 1 else -1) := by
  cases b <;> simp [transportSite,innerSite_hub,sub_eq_add_neg]

theorem transport_contribution (n : ℕ) (j : Fin (n+1)) (b : Bool)
    (v : Vertex (2*n+1) Column) :
    (transportSite n j b).contribution v =
      (if port n j.castSucc b = v then 1 else 0) +
      (if port n j.succ b = v then 1 else 0) := by
  have first : lower (previous (band n j) (band_positive n j)) = portRow n j.castSucc := by
    apply Fin.ext; simp [lower,previous,band,portRow]
  have last : upper (band n j) = portRow n j.succ := by
    apply Fin.ext; simp [upper,band,portRow]; omega
  cases b
  · simp only [transportSite,Bool.false_eq_true,ite_false,innerSite_forward,cycle_apply,
      first,last,port,Fin.val_castSucc,Fin.val_succ,phase_succ,add_zero,sub_add_cancel]
  · simp only [transportSite,ite_true,innerSite_backward,cycle_previous,
      first,last,port,Fin.val_castSucc,Fin.val_succ,phase_succ,sub_add_cancel,add_sub_cancel_right]

theorem chain_parity {V : Type*} [DecidableEq V] {m : ℕ}
    (points : Fin (m+1) → V) (v : V) :
    (∑ j : Fin m, ((if points j.castSucc = v then 1 else 0) +
       (if points j.succ = v then 1 else 0))) % 2 =
      ((if points 0 = v then 1 else 0) + (if points (Fin.last m) = v then 1 else 0)) % 2 := by
  have front := Fin.sum_univ_castSucc (fun j => if points j = v then (1:ℕ) else 0)
  have back := Fin.sum_univ_succ (fun j => if points j = v then (1:ℕ) else 0)
  rw [Finset.sum_add_distrib]
  omega

theorem transport_parity (n : ℕ) (v : Vertex (2*n+1) Column) :
    (∑ p : Fin (n+1) × Bool, (transportSite n p.1 p.2).contribution v) % 2 =
      ((if port n 0 false = v then 1 else 0) +
       (if port n (Fin.last (n+1)) false = v then 1 else 0) +
       (if port n 0 true = v then 1 else 0) +
       (if port n (Fin.last (n+1)) true = v then 1 else 0)) % 2 := by
  rw [Fintype.sum_prod_type_right]
  simp_rw [transport_contribution]
  have a := chain_parity (fun j => port n j false) v
  have b := chain_parity (fun j => port n j true) v
  simp only [Fintype.sum_bool]
  omega

end
end FourColor.FiveCylinder
