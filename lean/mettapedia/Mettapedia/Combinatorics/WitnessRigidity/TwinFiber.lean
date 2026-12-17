import Mettapedia.Combinatorics.WitnessRigidity.TwinLinear

/-!
# An entire affine graph in every middle fiber
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {Q : X × X × Z → Y}
  {u b : X} {v : Z} {t : Z → X}

theorem Chords.fiber (h : Chords Q u b v t) (q : Quadratic Q) (r : Regular Q b) (e : Z) :
    Q (0,b+h.linear q r e,v+e) = Q (0,b,v) := by
  let L := h.linear q r
  let c : X × X × Z := (0,b,v)
  let a : X × X × Z := (u,b+t 0,v)
  let d : X × X × Z := (0,L e,e)
  have f (w) : Q (a + (0,L w,w)) = 0 := by
    change Q (u+0,b+t 0+(t w-t 0),v+w) = 0
    rw [add_zero,add_assoc,add_sub_cancel,h.left]
  have z : Q a = 0 := by simpa [a] using h.left 0
  have i : Q (a+d) = 0 := f e
  have j : Q (a-d) = 0 := by
    rw [sub_eq_add_neg]
    simpa only [map_neg,d,Prod.neg_mk,neg_zero] using f (-e)
  have k : Q (c+d) = Q (c-d) := sub_eq_zero.mp (h.delta q e)
  have g := across q c d a
  rw [← k,i,j,z,zero_add,sub_zero,sub_zero,twice,neg_inj] at g
  simpa only [c,d,Prod.mk_add_mk,zero_add,L] using g

theorem affine_graph [Fintype X] [Fintype Z] (q : Quadratic Q) (r : Regular Q b)
    (n : Fintype.card Z * Fintype.card Z ≤ Fintype.card X)
    (u : X) (p : ∀ t, ∃ z, Q (u,t,z) = 0) (m : ∀ t, ∃ z, Q (-u,t,z) = 0)
    (v : Z) :
    Fintype.card X = Fintype.card Z * Fintype.card Z ∧
    ∃ L : Z →ₗ[F] X, Function.Injective L ∧ ∀ e, Q (0,b+L e,v+e) = Q (0,b,v) := by
  obtain ⟨eq,t,h⟩ := chords q r n u p m v
  exact ⟨eq,h.linear q r,h.inj_linear q r,h.fiber q r⟩

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
