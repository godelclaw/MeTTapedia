import Mettapedia.Combinatorics.WitnessRigidity.PalettePair

/-!
# The scalar reading must ignore all vertical variables in the affine case
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I J : Type*} {q : Input I → F} {R : J → Input I → F}

def Blind (q : Input I → F) := ∀ p : Input I, q p = q (p.1,0)

theorem Cut.blind [Fintype I] (m : 3 ≤ Fintype.card I) (h : Cut q R)
    (b : Straight q) : Blind q := by
  have vanish (v : Input I) (z : v.1 = 0) (p : Input I) (s : Signs p.1) :
      tilt q v p = 0 := by
    have a : tilt q v (p.1,0) = 0 := by
      by_contra f
      obtain ⟨y,i,t,c,d⟩ := tilt_pair m h.quad s f
      let x : Input I := (p.1,0)
      let r : Input I := (y,0)
      obtain ⟨w,n,g,e,k⟩ := h.common_dir m b z (p := x) (r := r) s t f c i
      have u : q (-(x+r)+rise w) = q (-(x+r)) := by
        rw [tilt_add (f := q) (-(x+r)) (rise w),e,b _ rfl,add_zero,add_zero]
      have l (j : J) : R j (-(x+r)+rise w) = R j (-(x+r)) := by
        have o := diff_affine (h.row j) (rise w) x r
        simpa [(k j).1,(k j).2,sub_eq_zero] using o
      have v0 : Valid (-(x+r)).1 (-(x+r)).2 := by simp [Valid,x,r]
      have j0 := h.separate _ _ u.symm (fun j => (l j).symm) v0
      apply n
      ext j
      by_cases ji : j = i
      · exact ji.symm ▸ g
      simpa [x,r,rise] using j0 j (by simpa [x,r,rise] using congrArg Neg.neg (d j ji))
    have e := tilt_move h.quad (p.1,0) v (0,p.2)
    simpa [Prod.mk_add_mk,a,b.flat h.quad z (w := (0,p.2)) rfl] using e
  intro p
  let v : Input I := (0,p.2)
  have f := affine_extend (tilt q v) (tilt_affine h.quad v) (vanish v rfl) (p.1,0)
  simpa [v,Prod.mk_add_mk,b v rfl,f] using tilt_add (f := q) (p.1,0) v

theorem Blind.move (b : Blind q) (p v : Input I) (d : v.1 = 0) :
    q (p+v) = q p := by
  rw [b (p+v),b p]
  simp [d]

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
