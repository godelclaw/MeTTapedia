import Mettapedia.Combinatorics.WitnessRigidity.LocalProbeGrid

/-!
# Two-column minors are quadratic tests on the sign centres
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn
variable {I Y : Type*} [DecidableEq I] [Fintype I] [AddCommGroup Y] [Module F Y]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Y →ₗ[F] F} {x : Word I} {i : I}

theorem affine_amount (j : I × Bool) : Affine (sample I) act amount (amount j) := by
  intro k
  obtain ⟨i,b⟩ := j
  cases b
  · exact ⟨0,fun _ _ => by simp [amount]⟩
  refine ⟨(axis k.1 k.2 i).1 + (axis k.1 k.2 i).2,fun x _ => ?_⟩
  simp only [act,amount,ite_true,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem affine_column (μ : Y →ₗ[F] F) (L : Word I →ₗ[F] Y)
    (B : Word I →ₗ[F] Word I →ₗ[F] Y) (v : Word I) :
    Affine (sample I) act amount (fun x => μ (jacobian L B x v)) := by
  intro k
  refine ⟨μ (crossTerm B (axis k.1 k.2) v),fun x _ => ?_⟩
  simp only [act,jac_add,crossTerm,map_add,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

def minor (μ ν : Y →ₗ[F] F) (L : Word I →ₗ[F] Y)
    (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) (x : Word I) : F :=
  μ (jacobian L B x (horizontal i)) * ν (D L B x i) -
    ν (jacobian L B x (horizontal i)) * μ (D L B x i)

theorem quadratic (μ ν : Y →ₗ[F] F) (L : Word I →ₗ[F] Y)
    (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) :
    Degree (sample I) act amount 2 (minor μ ν L B i) := by
  have t (f g : Y →ₗ[F] F) := (affine_column f L B (horizontal i)).mul (grid I)
    affine_amount (affine_column g L B (upright i)).one
  exact (t μ ν).sub (t ν μ)

omit [Fintype I] in
theorem radial_minor (μ ν : Y →ₗ[F] F) (L : Word I →ₗ[F] Y)
    (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) (x : Word I) :
    μ (A L B x i)*ν (D L B x i) - ν (A L B x i)*μ (D L B x i) =
      ((x i).1+(x i).2)*minor μ ν L B i x := by
  have e : A L B x i = ((x i).1+(x i).2) • jacobian L B x (horizontal i) +
      (x i).1 • D L B x i := by
    have r : ray x i = ((x i).1+(x i).2) • horizontal i + (x i).1 • upright i := by
      rw [← Detach.slot_eq i ((x i).1+(x i).2,(x i).1)]
      simp [Detach.slot,ray]
    change jacobian L B x (ray x i) = _
    rw [r,map_add,map_smul,map_smul]
    rfl
  rw [e]
  simp only [minor,map_add,map_smul,smul_eq_mul]
  ring

end Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
