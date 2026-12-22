import Mettapedia.Combinatorics.WitnessRigidity.MassFrame

/-!
# Independent squares give four units for every linear perturbation
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {H : Form}

theorem independent (h : ∀ a b, H a b = H b a) (q : Plane.Two ⊤ H)
    (L : P →ₗ[F] P) : Plan (Plane.quad L H) 4 := by
  obtain ⟨v,_,u,_,n,t⟩ := q.mixed h
  obtain ⟨p,a,b⟩ := Plane.separate t
  have i : u ≠ 0 := by intro z; simp [z] at b
  have o : v ∉ Submodule.span F {u} := by
    intro l
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp l
    have d : c ≠ 0 := by intro g; simp [g] at e; simp [← e] at n
    have r : H v v = c • H u v := by
      calc H v v = H (c • u) v := by rw [e]
           _ = _ := by simp
    rw [r,map_smul,b,smul_eq_mul,mul_one] at a
    exact d a
  obtain ⟨E,k⟩ := axes i o
  let f := Plane.quad L H ∘ E
  let r := p (L v)
  let A (s : F) := Plane.quad L H (s • u)
  let D (s : F) := Plane.shift L H (s • u) v
  have ev (s l : F) : f ![s,l] = A s + l • D s + l^2 • H v v := by
    unfold f A D
    rw [Function.comp_apply,k]
    exact Plane.expand L H (s • u) v l
  have proj (s l : F) : p (f ![s,l]) = p (A s) + l*(r-s) := by
    rw [ev]
    have w : p (D s) = r-s := by
      simp only [D,r,Plane.shift,map_add,map_smul,LinearMap.smul_apply,h v u,
        b,smul_eq_mul,mul_one]
      rw [sub_eq_add_neg,show -s = s+s from (by decide : ∀ t : F, -t = t+t) _]
      abel
    simp [w,a]
  have z : ∃ l : F, f ![r,l] ≠ f ![r,0] := by
    by_contra! e
    have e₁ := e 1
    have e₂ := e (-1)
    rw [ev,ev] at e₁ e₂
    simp only [one_pow,one_smul,neg_one_smul,neg_one_sq,zero_smul,zero_pow (by decide : 2 ≠ 0),
      add_zero] at e₁ e₂
    have j : (2:F) • H v v = 0 := by
      rw [two_smul]
      linear_combination (norm := abel) e₁ + e₂
    exact n ((smul_eq_zero.mp j).resolve_left (by decide))
  obtain ⟨l,j⟩ := z
  apply Plan.transport E.toEquiv
  exact split_level f p (p (A r)) (profile _ r (p ∘ A) proj)
    ![r,l] ![r,0] (by simp [proj]) (by simp [proj]) j

end Mettapedia.Combinatorics.WitnessRigidity.Mass
