import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeLive

/-!
# Eliminating the mixed coefficients from a passing sample
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe
variable {I Y : Type*} [DecidableEq I] [Fintype I] [AddCommGroup Y] [Module F Y]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {x : Word I} {i j : I}

omit [Fintype I] in
theorem resolve_ray {w : Word I} (s : signs x)
    (e : crossTerm B (upright i) w = 0) (r : crossTerm B (ray x i) w = 0) :
    crossTerm B (horizontal i) w = 0 := by
  have a : ray x i = ((x i).1+(x i).2) • horizontal i + (x i).1 • upright i := by
    rw [← Detach.slot_eq i ((x i).1+(x i).2,(x i).1)]
    simp [ray,Detach.slot]
  rw [a] at r
  simp only [crossTerm,map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply] at r
  rw [add_add_add_comm,← smul_add,← smul_add] at r
  unfold crossTerm at e
  rw [e,smul_zero,add_zero] at r
  exact (smul_eq_zero.mp r).resolve_left (s i)

theorem Pass.one (p : Pass L B)
    (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (n : j ≠ i) : crossTerm B (horizontal i) (upright j) = 0 := by
  obtain ⟨z,u,h⟩ := p.live sep i
  have a := (along n (x := anchor z) (fun t => p.vertical z u j t i)).resolve_left
    (fun e => h e.1)
  exact resolve_ray u.sign (p.vertical_pair n.symm) a.2

omit [Fintype I] in
theorem change_column {w : Word I} (e : w i = 0)
    (v : crossTerm B w (upright i) = 0)
    (h : D L B x i ≠ 0) (a : ¬active L B i x) (b : ¬active L B i (x+w)) :
    crossTerm B (ray x i) w = 0 := by
  have z : A L B x i = 0 := Classical.byContradiction fun t => a ⟨h,t⟩
  have k : D L B (x+w) i ≠ 0 := by
    change jacobian L B (x+w) (upright i) ≠ 0
    rw [jac_add,v,add_zero]
    exact h
  have t : A L B (x+w) i = 0 := Classical.byContradiction fun g => b ⟨k,g⟩
  have r : ray (x+w) i = ray x i := by simp [ray,e]
  change jacobian L B (x+w) (ray (x+w) i) = 0 at t
  change jacobian L B x (ray x i) = 0 at z
  rw [r,jac_add,z,zero_add] at t
  simpa only [crossTerm,add_comm] using t

theorem Pass.two (p : Pass L B)
    (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (n : j ≠ i) : crossTerm B (horizontal i) (horizontal j) = 0 := by
  obtain ⟨z,u,h⟩ := p.live sep i
  let t := z.1+z.2
  have k : t ≠ 0 := u.sign (I := I) j
  have a : crossTerm B (t • horizontal j) (upright i) = 0 := by
    simpa [crossTerm,smul_add] using congrArg (t • ·) (p.one sep n.symm)
  have f := change_column (w := t • horizontal j) (by simp [horizontal,n.symm]) a h
    (p.constant z k i) (p.change z u j i)
  simp only [crossTerm,map_smul,LinearMap.smul_apply,← smul_add] at f
  apply resolve_ray u.sign _ ((smul_eq_zero.mp f).resolve_left k)
  simpa only [crossTerm,add_comm] using p.one sep n.symm

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
