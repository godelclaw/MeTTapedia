import Mettapedia.Combinatorics.WitnessRigidity.PaletteSigns

/-!
# One scalar quadratic cannot isolate the origin of three trits
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I J : Type*} {q : Input I → F} {R : J → Input I → F}

def tint (h : Quadratic q) (v : Input I) : Vec I →ₗ[F] F := (h.lin v).comp rise

@[simp] theorem tint_apply (h : Quadratic q) (v : Input I) (y : Vec I) :
    tint h v y = polar q v (rise y) := rfl

theorem transverse [Fintype I] (m : 3 ≤ Fintype.card I) (A B : Vec I →ₗ[F] F) :
    ∃ z, z ≠ 0 ∧ A z = 0 ∧ B z = 0 := by
  classical
  by_contra! h
  have inj : Function.Injective (A.prod B) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro z e
    by_contra n
    exact h z n (congrArg Prod.fst e) (congrArg Prod.snd e)
  have f := Fintype.card_le_of_injective _ inj
  simp only [Vec,Fintype.card_fun,Fintype.card_prod,F,ZMod.card] at f
  have := Nat.pow_le_pow_right (by decide : 0 < 3) m
  omega

variable {X : Type*} [AddCommGroup X] [Module F X] {f : X → F}

theorem only_linear (h : Quadratic f) (iso : ∀ v, f 0 = f v → v = 0)
    {v : X} (n : v ≠ 0) : sq f v = 0 ↔ tilt f v 0 ≠ 0 := by
  have a : ∀ t : F, t ≠ 0 → t * tilt f v 0 + t^2 * sq f v ≠ 0 := by
    intro t nt e
    apply smul_ne_zero nt n
    apply iso
    have d := tilt_line h 0 v t
    rw [zero_add,add_assoc,e,add_zero] at d
    exact d.symm
  exact (show ∀ u c : F, (∀ t : F, t ≠ 0 → t*u+t^2*c ≠ 0) →
    (c = 0 ↔ u ≠ 0) by decide) _ _ a

def axis (h : Quadratic f) : X →ₗ[F] F := by
  have add (a b : X) : tilt f (a+b) 0 = tilt f a 0 + tilt f b 0 := by
    simp only [tilt,sq_add h,h.left]
    unfold polar
    ring
  exact ⟨⟨fun v => tilt f v 0,add⟩,trit_scale add⟩

theorem anisotropic [Fintype I] (m : 3 ≤ Fintype.card I) {g : Vec I → F} (h : Quadratic g)
    (iso : ∀ v, g 0 = g v → v = 0) {v : Vec I} (n : v ≠ 0) : sq g v ≠ 0 := by
  intro z
  have e : axis h v ≠ 0 := (only_linear h iso n).mp z
  obtain ⟨w,p,r,_⟩ := transverse m (axis h) 0
  have b (u : Vec I) (a : axis h u = 0) : sq g (v+u) = 0 := by
    have c : axis h (v+u) ≠ 0 := by rwa [map_add,a,add_zero]
    exact (only_linear h iso (v := v+u) (fun d => c (by rw [d,map_zero]))).mpr c
  have d := b w r
  have t := b ((-1:F) • w) (by simp [r])
  rw [sq_add h,z,zero_add] at d
  rw [sq_add h,z,zero_add,sq_smul h,trit_scale (h v),smul_eq_mul] at t
  apply (only_linear h iso p).mp _ r
  exact neg_eq_zero.mp (by rw [← twice]; linear_combination d + t)

omit [Module F X] in
theorem orth_ne (h : Quadratic f) {v w : X} (n : sq f v ≠ 0)
    (e : polar f v w = 0) : v + w ≠ 0 := by
  intro z
  have g := h v v w
  rw [z,e,add_zero] at g
  exact n (by rw [sq,← g]; simp [polar])

theorem equal_sq [Fintype I] (m : 3 ≤ Fintype.card I) {f : Vec I → F}
    (h : Quadratic f) (iso : ∀ v, f 0 = f v → v = 0)
    {v w : Vec I} (a : v ≠ 0) (b : w ≠ 0) (e : polar f v w = 0) : sq f v = sq f w := by
  have n := anisotropic m h iso a
  have d := anisotropic m h iso (orth_ne h n e)
  rw [sq_add h,e,add_zero] at d
  exact (show ∀ x y : F, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → x = y by decide)
    _ _ n (anisotropic m h iso b) d

theorem no_isolation [Fintype I] (m : 3 ≤ Fintype.card I) (h : Quadratic q)
    (iso : ∀ v, q 0 = q (rise v) → v = 0) : False := by
  let g (x : Vec I) := q (rise x)
  have a : Quadratic g := by
    intro x y z
    simpa only [g,polar,map_add,map_zero] using h (rise x) (rise y) (rise z)
  have b : ∀ v, g 0 = g v → v = 0 := by simpa [g] using iso
  obtain ⟨u,n,_,_⟩ := transverse (I := I) m 0 0
  obtain ⟨v,p,e,_⟩ := transverse m (a.lin u) 0
  obtain ⟨w,r,d,t⟩ := transverse m (a.lin u) (a.lin v)
  simp only [Quadratic.lin_apply] at e d t
  have y := anisotropic m a b n
  have k := equal_sq m a b (orth_ne a y e) r (by rw [a.left,d,t,add_zero])
  rw [sq_add a,e,add_zero,← equal_sq m a b n p e,← equal_sq m a b n r d] at k
  exact y (add_left_cancel (k.trans (add_zero _).symm))

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
