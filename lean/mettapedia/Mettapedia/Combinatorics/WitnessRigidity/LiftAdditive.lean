import Mettapedia.Combinatorics.WitnessRigidity.LiftCurvature

/-!
# An obstruction from the zero-mask graph alone

At each site take both signs. Suppose adding the corresponding lifts
at distinct sites still gives a solution, after translating the origin
to an accepted zero input. If the vertical sums of opposite signs
span even after deletion of any one site, all vertical products
on the zero-mask slice vanish.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I Y Z : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {q : Point I Z → Y}

def atZero (a : I → Bool → Z) (i : I) (b : Bool) : Point I Z :=
  (Pi.single i (if b then 1 else -1),0,a i b)

def opposite (a : I → Bool → Z) (i : I) := a i true + a i false

structure AdditiveBase (q : Point I Z → Y) (a : I → Bool → Z) : Prop where
  quad : Quadratic q
  zero : q 0 = 0
  site : ∀ i b, q (atZero a i b) = 0
  pair : ∀ i j, i ≠ j → ∀ b c, q (atZero a i b + atZero a j c) = 0
  span : ∀ i, Submodule.span F (opposite a '' {j | j ≠ i}) = ⊤

namespace AdditiveBase

variable {a : I → Bool → Z} (p : AdditiveBase q a)

omit [Module F Z] in
theorem sum (a : I → Bool → Z) (i : I) :
    atZero a i true + atZero a i false = (0,0,opposite a i) := by
  ext j <;> simp [atZero,opposite,Pi.single_apply]
  split <;> simp

include p

theorem site_orthogonal (i : I) (b : Bool) (z : Z) :
    polar q (atZero a i b) (vertical I Z z) = 0 := by
  let L := (p.quad.lin (atZero a i b)).comp (vertical I Z)
  have h : Submodule.span F (opposite a '' {j | j ≠ i}) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,ne,rfl⟩
    have e (c) : polar q (atZero a i b) (atZero a j c) = 0 := by
      rw [polar,p.pair i j (Ne.symm ne),p.site,p.site,p.zero]
      simp
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    change polar q _ (0,0,opposite a j) = 0
    rw [← sum,p.quad,e,e,zero_add]
  rw [p.span] at h
  exact LinearMap.mem_ker.mp (h Submodule.mem_top)

variable [Nonempty I]

theorem vertical_orthogonal (z t : Z) :
    polar q (vertical I Z z) (vertical I Z t) = 0 := by
  let L := (p.quad.lin (vertical I Z z)).comp (vertical I Z)
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have h : Submodule.span F (opposite a '' {j | j ≠ i}) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,_,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    change polar q _ (0,0,opposite a j) = 0
    rw [← sum,symmetric,p.quad.left,p.site_orthogonal,p.site_orthogonal,zero_add]
  rw [p.span] at h
  exact LinearMap.mem_ker.mp (h Submodule.mem_top)

theorem input_orthogonal [Fintype I] (x : Vec I) (z : Z) :
    polar q (vertical I Z z) (x,0,0) = 0 := by
  have axis (i : I) : polar q (vertical I Z z) (delta i) = 0 := by
    have h := p.site_orthogonal i true z
    have g : atZero a i true = delta i + vertical I Z (a i true) := by
      simp [atZero,delta,vertical,Prod.mk_add_mk]
    rw [g,symmetric,p.quad,p.vertical_orthogonal,add_zero] at h
    exact h
  have total : (∑ i, x i • (delta i : Point I Z)) = (x,0,0) := by
    ext j <;> simp [delta,Prod.fst_sum,Prod.snd_sum,sum_apply,Pi.single_apply,mul_ite]
  rw [← total]
  change p.quad.lin (vertical I Z z) (∑ i, x i • (delta i : Point I Z)) = 0
  rw [map_sum]
  simp [axis]

noncomputable def response (p : AdditiveBase q a) (y : Vec I) : Z →ₗ[F] Y := by
  let L (z : Z) := q (0,y,z) - q (0,y,0)
  have add (z t) : L (z+t) = L z + L t := by
    have e (v) : L v = q (vertical I Z v) + polar q (0,y,0) (vertical I Z v) := by
      have u := sum_value p.zero (0,y,0) (vertical I Z v)
      have v' : (0,y,0) + vertical I Z v = (0,y,v) := by simp [vertical,Prod.mk_add_mk]
      unfold L
      rw [v'] at u
      rw [u]
      abel
    rw [e,e,e,map_add,sum_value p.zero,p.vertical_orthogonal,p.quad]
    abel
  exact ⟨⟨L,add⟩,trit_scale add⟩

theorem form [Fintype I] (x y : Vec I) (z : Z) :
    q (x,y,z) = bare q x y + p.response y z := by
  have g : (x,y,(0 : Z)) = (x,0,0) + (0,y,(0 : Z)) := by simp [Prod.mk_add_mk]
  have e := sum_value p.zero (x,y,0) (vertical I Z z)
  have u := sum_value p.zero (0,y,0) (vertical I Z z)
  rw [symmetric] at e u
  rw [g,p.quad,p.input_orthogonal,zero_add] at e
  simp only [vertical,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_add_mk,add_zero,zero_add] at e u
  change _ = q (x,y,0) + (q (0,y,z)-q (0,y,0))
  rw [u,e]
  abel

theorem bound [Fintype I] [Module.Finite F Z] (proj : Exact q) :
    Fintype.card I ≤ finrank F Z :=
  affine_witness p.quad proj p.response p.form

end AdditiveBase
end Mettapedia.Combinatorics.WitnessRigidity.Lift
