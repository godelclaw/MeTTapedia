import Mettapedia.Combinatorics.WitnessRigidity.TwinChords

/-!
# The affine map on the second inputs
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {Q : X × X × Z → Y}
  {u b : X} {v : Z} {t : Z → X}

theorem compare (q : Quadratic Q) (r : Regular Q b) (a c : X) (v e : Z)
    (i : oddAt Q (0,b,v) (0,a,e) = 0)
    (j : oddAt Q (0,b,v) (0,c,e) = 0) : a = c := by
  apply r v
  have g (t : X) (h : oddAt Q (0,b,v) (0,t,e) = 0) :
      Q (0,b+t,v) - Q (0,b-t,v) = -oddAt Q (0,b,v) (0,0,e) := by
    have d := odd_add q (0,b,v) (0,t,0) (0,0,e)
    rw [show (0,t,0)+(0,0,e) = ((0,t,e) : X × X × Z) by simp,h] at d
    simpa only [oddAt,Prod.mk_add_mk,Prod.mk_sub_mk,zero_add,add_zero,sub_zero] using
      eq_neg_of_add_eq_zero_left d.symm
  exact (g _ i).trans (g _ j).symm

theorem Chords.add (h : Chords Q u b v t) (q : Quadratic Q) (r : Regular Q b) (e f : Z) :
    t (e+f) - t 0 = (t e-t 0) + (t f-t 0) := by
  apply compare q r _ _ v (e+f) (h.delta q _)
  have a := odd_add q (0,b,v) (0,t e-t 0,e) (0,t f-t 0,f)
  rw [h.delta q,h.delta q,zero_add] at a
  simpa only [Prod.mk_add_mk,zero_add] using a

def Chords.linear (h : Chords Q u b v t) (q : Quadratic Q) (r : Regular Q b) : Z →ₗ[F] X :=
  ⟨⟨fun e => t e-t 0,h.add q r⟩,trit_scale (h.add q r)⟩

theorem Chords.inj_linear (h : Chords Q u b v t) (q : Quadratic Q) (r : Regular Q b) :
    Function.Injective (h.linear q r) := fun _ _ e => h.inj (sub_left_inj.mp e)

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
