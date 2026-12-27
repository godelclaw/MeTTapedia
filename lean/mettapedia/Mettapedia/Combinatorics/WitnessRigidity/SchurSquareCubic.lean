import Mettapedia.Combinatorics.WitnessRigidity.SchurSquareDivide

/-!
# The same linear factor divides every cubic vanishing on the pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem Divides.cubic (d : Divides A t i j f)
    (hx : x ∈ A) (xi : x i = 1) (xj : x j = 0)
    (hy : y ∈ A) (yj : y j = 1) (yi : y i = 0) (hz : z ∈ A*A*A) :
    ∃ w ∈ A*A, ∀ k ∈ t, z k = f k * w k + z i * (x k)^3 + z j * (y k)^3 := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    have ux := mul_mem_mul hx hx
    have uy := mul_mem_mul hy hy
    obtain ⟨p,hp,ep⟩ := d _ (sub_mem (sub_mem ha ((A*A).smul_mem (a i) ux))
      ((A*A).smul_mem (a j) uy)) (by simp [xi,yi]) (by simp [xj,yj])
    obtain ⟨q,hq,eq⟩ := d _ (sub_mem (mul_mem_mul hx hb) ((A*A).smul_mem (b i) ux))
      (by simp [xi]) (by simp [xj])
    obtain ⟨r,hr,er⟩ := d _ (sub_mem (mul_mem_mul hy hb) ((A*A).smul_mem (b j) uy))
      (by simp [yi]) (by simp [yj])
    refine ⟨_,add_mem (add_mem (mul_mem_mul hp hb) ((A*A).smul_mem (a i) (mul_mem_mul hx hq)))
      ((A*A).smul_mem (a j) (mul_mem_mul hy hr)),?_⟩
    intro k hk
    have P := ep k hk
    have Q := eq k hk
    have R := er k hk
    simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at P Q R ⊢
    calc
      _ = (f k * p k) * b k + a i * x k * (f k * q k) + a j * y k * (f k * r k) +
          a i * b i * (x k)^3 + a j * b j * (y k)^3 := by rw [← P,← Q,← R]; ring
      _ = _ := by ring
  rintro a b ⟨p,hp,ep⟩ ⟨q,hq,eq⟩
  refine ⟨_,add_mem hp hq,?_⟩
  intro k hk
  simp only [Pi.add_apply,ep k hk,eq k hk]
  ring

omit [Fintype I] in
theorem Divides.shorten (d : Divides A t i j f)
    (hx : x ∈ A) (xi : x i = 1) (xj : x j = 0)
    (hy : y ∈ A) (yj : y j = 1) (yi : y i = 0) (hz : z ∈ A*A*A)
    (zi : z i = 0) (zj : z j = 0) :
    ∃ w ∈ A*A, ∀ k ∈ t, z k = f k * w k := by
  obtain ⟨w,hw,h⟩ := d.cubic hx xi xj hy yj yi hz
  exact ⟨w,hw,fun k hk => by simpa [zi,zj] using h k hk⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
