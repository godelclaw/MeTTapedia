import Mettapedia.Combinatorics.WitnessRigidity.ClashPrice

/-!
# Vertical differences through any center
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette
variable {Y Z I : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}
  {T : Vec I × Z → Y}

def relative (P : Input I → Y) (x b y : Vec I) := P (x,b+y) - P (x,b)

def Regular (P : Input I → Y) (x b : Vec I) : Prop :=
  Function.Injective (fun y => P (x,b+y) - P (x,b-y))

omit [Module F Y] in
theorem relative_polar (p : Quadratic P) (x b u v : Vec I) :
    polar (relative P x b) u v = polar P (rise u) (rise v) := by
  have g := p.left (x,b) (rise u) (rise v)
  simp only [polar,rise,LinearMap.inr_apply,Prod.mk_add_mk,add_zero,add_assoc] at g
  simp only [polar,relative,add_zero,sub_self,rise,LinearMap.inr_apply,Prod.mk_add_mk]
  linear_combination (norm := abel) g

omit [Module F Y] in
theorem relative_quad (p : Quadratic P) (x b : Vec I) : Quadratic (relative P x b) := by
  intro u v w
  rw [relative_polar p,relative_polar p,relative_polar p,map_add,p]

omit [Module F Y] in
theorem Regular.injective {x b : Vec I} (inj : Regular P x b) :
    Function.Injective (fun y => relative P x b y - relative P x b (-y)) := by
  intro a c h
  apply inj
  simp only [relative,sub_sub_sub_cancel_right] at h
  simpa only [sub_eq_add_neg] using h

def gradient (p : Quadratic P) (u : Vec I) : Vec I →ₗ[F] Y := p.lin (u,0) ∘ₗ rise

theorem relative_add (p : Quadratic P) (x b u v : Vec I) :
    relative P x b v + gradient p u v = relative P (x+u) b v := by
  have g := p.left (x,b) (u,0) (rise v)
  simp only [polar,rise,LinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero] at g
  change _ + polar P (u,0) (rise v) = _
  simp only [relative,polar,rise,LinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero]
  linear_combination (norm := abel) -g

theorem relative_sub (p : Quadratic P) (x b u v : Vec I) :
    relative P x b v - gradient p u v = relative P (x-u) b v := by
  have g := relative_add p x b (-u) v
  have t := p.neg (rise v) (u,0)
  rw [symmetric,symmetric (q := P) (rise v)] at t
  simp only [Prod.neg_mk,neg_zero] at t
  simpa only [gradient,LinearMap.comp_apply,Quadratic.lin_apply,t,sub_eq_add_neg] using g

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
