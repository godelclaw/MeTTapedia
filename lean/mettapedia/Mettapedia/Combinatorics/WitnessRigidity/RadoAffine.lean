import Mettapedia.Combinatorics.WitnessRigidity.RadoGrid

/-!
# Affine changes on complete grids preserve each degree space
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module Locus
variable {I X : Type*} [Fintype I] [DecidableEq I] {p : X → I → F} {b : I → ℕ}

variable {e : X → X} {d : ℕ} {f : X → F}

def Affine (p : X → I → F) (e : X → X) :=
  ∀ i, ∃ (L : (I → F) →ₗ[F] F) (v : F), ∀ x, p (e x) i = L (p x) + v

theorem affine_step (g : Grid p b) (a : Affine p e) (h : f ∈ space p b d) (i : I) :
    (fun x => f x * p (e x) i) ∈ space p b (d+1) := by
  obtain ⟨L,v,r⟩ := a i
  have t := (space p b (d+1)).add_mem (g.linear L h)
    ((space p b (d+1)).smul_mem v (mono p b d.le_succ h))
  simpa only [r,mul_add,mul_comm (f _) v,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using! t

theorem affine_power (g : Grid p b) (a : Affine p e) (h : f ∈ space p b d)
    (i : I) (n : ℕ) :
    (fun x => f x * p (e x) i ^ n) ∈ space p b (d+n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [pow_succ,← mul_assoc,← Nat.add_assoc]
    exact affine_step g a ih i

theorem affine_product (g : Grid p b) (a : Affine p e) (u : Index b) (s : Finset I) :
    (fun x => ∏ i ∈ s, p (e x) i ^ (u i).val) ∈ space p b (∑ i ∈ s, (u i).val) := by
  induction s using Finset.induction_on with
  | empty => simpa using one p b
  | @insert i s n ih =>
    simp only [prod_insert n,sum_insert n]
    rw [add_comm]
    simpa only [mul_comm] using affine_power g a ih i (u i).val

theorem affine_space (g : Grid p b) (a : Affine p e) (h : f ∈ space p b d) :
    f ∘ e ∈ space p b d := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨t,r,rfl⟩ := mem_image.mp hu
    exact mono p b (mem_filter.mp r).2 (affine_product g a t univ)
  | zero => exact Submodule.zero_mem _
  | add u v _ _ r t => exact Submodule.add_mem _ r t
  | smul c u _ r => exact Submodule.smul_mem _ c r

end Mettapedia.Combinatorics.WitnessRigidity.Rado
