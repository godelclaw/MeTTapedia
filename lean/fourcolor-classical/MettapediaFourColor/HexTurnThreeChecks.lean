import MettapediaFourColor.HexTurnPostShift

/-!
# Three connectivity obstructions to replacing a comparison
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

def Needs (H : SimpleGraph V) (x y u v : V) (p : V → F2) :=
  ¬ H.Reachable x y ∧
    (H.Reachable u v → p u = p v) ∧
    (H.Reachable x u → H.Reachable y v → p u ≠ p v) ∧
    (H.Reachable x v → H.Reachable y u → p u ≠ p v)

variable {H : SimpleGraph V} {g : V → F2}

theorem FixedOn.needs (a : FixedOn H g) (e : g x ≠ g y)
    (w : (p + g) u = (p + g) v) : Needs H x y u v p := by
  rw [Pi.add_apply,Pi.add_apply] at w
  refine ⟨fun i => e (a i),fun h => ?_,fun i j t => ?_,fun i j t => ?_⟩
  · rw [a h] at w
    exact add_right_cancel w
  · rw [t,← a i,← a j] at w
    exact e (add_left_cancel w)
  rw [t,← a i,← a j] at w
  exact e (add_left_cancel w).symm

theorem separation (H : SimpleGraph V) (x : V)
    (e : ¬ H.Reachable x y) : ∃ g, FixedOn H g ∧ g x ≠ g y := by
  let g (z) : F2 := if H.Reachable x z then 1 else 0
  refine ⟨g,?_,by simp [g,e]⟩
  intro i j ij
  have t : H.Reachable x i ↔ H.Reachable x j :=
    ⟨fun a => a.trans ij,fun a => a.trans ij.symm⟩
  simp only [g,t]

theorem FixedOn.change (a : FixedOn H g) (e : g x ≠ g y)
    (w : ¬ H.Reachable x u) (z : ¬ H.Reachable y u) (uv : ¬ H.Reachable u v)
    (p : V → F2) : ∃ f, FixedOn H f ∧ f x ≠ f y ∧ (p + f) u = (p + f) v := by
  let f (i) := if H.Reachable u i then p u + p v + g v else g i
  have away (i) (d : ¬ H.Reachable i u) : f i = g i :=
    ite_eq_right (fun k => d k.symm)
  refine ⟨f,?_,by rw [away x w,away y z]; exact e,?_⟩
  · intro i j ij
    have t : H.Reachable u i ↔ H.Reachable u j :=
      ⟨fun b => b.trans ij,fun b => b.trans ij.symm⟩
    simp only [f,t,a ij]
  simp only [Pi.add_apply,f,Reachable.rfl,ite_true,ite_eq_right uv]
  rw [← add_assoc,← add_assoc,zmod2_add_self,zero_add]

theorem Needs.solve (h : Needs H x y u v p) :
    ∃ g, FixedOn H g ∧ g x ≠ g y ∧ (p + g) u = (p + g) v := by
  obtain ⟨g,a,e⟩ := separation H x h.1
  by_cases same : H.Reachable u v
  · exact ⟨g,a,e,by rw [Pi.add_apply,Pi.add_apply,h.2.1 same,a same]⟩
  by_cases iu : ¬ H.Reachable x u ∧ ¬ H.Reachable y u
  · exact a.change e iu.1 iu.2 same p
  by_cases iv : ¬ H.Reachable x v ∧ ¬ H.Reachable y v
  · obtain ⟨b,c,d,z⟩ := a.change e iv.1 iv.2 (fun t => same t.symm) p
    exact ⟨b,c,d,z.symm⟩
  refine ⟨g,a,e,?_⟩
  have two {a b c d : F2} (ab : a ≠ b) (cd : c ≠ d) : a+c = b+d :=
    (show ∀ a b c d : F2, a ≠ b → c ≠ d → a+c = b+d by decide +kernel) _ _ _ _ ab cd
  rw [Pi.add_apply,Pi.add_apply]
  rcases not_and_or.mp iu with xu|yu <;> rcases not_and_or.mp iv with xv|yv <;>
    simp only [not_not] at *
  · exact (same (xu.symm.trans xv)).elim
  · rw [← a xu,← a yv]
    exact two (h.2.2.1 xu yv) e
  · rw [← a yu,← a xv]
    exact two (h.2.2.2 xv yu) e.symm
  exact (same (yu.symm.trans yv)).elim

end
end FourColor.HexTurn
