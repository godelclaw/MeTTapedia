import Mettapedia.Combinatorics.WitnessRigidity.TurnSpan
import Mettapedia.Combinatorics.WitnessRigidity.TurnWords

/-!
# A pair of isolated sites would give a collision across verdicts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Turn
open Finset Module Cross Cross.Ternary
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
variable {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {c : Word I} {i j k : I}

variable [Fintype I]

theorem Test.clash (p : Test d L B) (s : signs c) (n : j ≠ i)
    (u : flat B i) (v : flat B j) {t : F} (nz : t ≠ 0)
    (r : D L B c j = t • D L B c i)
    {x y : F} (h : crossTerm B (ray c i) (drift i j t) = x • D L B c i)
    (g : crossTerm B (ray c j) (drift i j t) = y • D L B c i) : False := by
  obtain ⟨a,b,w,zero⟩ :=
    (by decide : ∀ x y : F, ∃ a b : F, (a = -1 ∨ b = -1) ∧ a*x+b*y=0) x y
  have e : jacobian L B c (drift i j t) = 0 := by
    rw [drift,map_sub,map_smul]
    exact sub_eq_zero.mpr r.symm
  have z : jacobian L B (adjust c i j a b) (drift i j t) = 0 := by
    rw [adjust,jac_add,e,zero_add,cross_add,h,g,← mul_smul,← mul_smul,
      ← add_smul,zero,zero_smul]
  apply p.sep _ (adjust_legal s n a b) _ (adjust_forbidden c n nz w)
  rw [Ternary.expand,z,drift_square u v,add_zero,add_zero]

theorem Test.no_link (p : Test d L B) (s : signs c)
    (e : isolated B i) (f : isolated B j) (l : Link (D L B c) i j) : False := by
  have u := p.no_square s l e
  have v := p.no_square s l.symm f
  obtain ⟨⟨a,aa⟩,⟨b,ba⟩⟩ := p.both s l u v
  obtain ⟨⟨d',dd⟩,⟨g,gg⟩⟩ := p.both s l.symm v u
  obtain ⟨t,n,r⟩ := l.rel
  apply p.clash s l.diff u v n r (x := t*a-g*t) (y := t*b-d'*t)
  · rw [cross_drift]
    change t • R B c i i - R B c i j = _
    rw [aa,gg,r,sub_smul,mul_smul,mul_smul]
  · rw [cross_drift]
    change t • R B c j i - R B c j j = _
    rw [ba,dd,r,sub_smul,mul_smul,mul_smul]

end Mettapedia.Combinatorics.WitnessRigidity.Turn
