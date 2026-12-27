import Mettapedia.Combinatorics.WitnessRigidity.SchurNormalizeProduct

/-!
# The lower bound holds with arbitrary column scales and zeros
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem full_lower (a : Spike A o) (b : Spike B o) (c : Spike C o) (d : Spike D o) (e : Spike E o)
    (fa : Full A) (fb : Full B) (fc : Full C) (fd : Full D) (fe : Full E)
    (target : w o ≠ 0) (rel : Relation w (A*(B*(C*(D*E))))) :
    15 ≤ Fintype.card I := by
  obtain ⟨x,nx,ax⟩ := a.normalize fa
  obtain ⟨y,ny,by'⟩ := b.normalize fb
  obtain ⟨z,nz,cz⟩ := c.normalize fc
  obtain ⟨u,nu,du⟩ := d.normalize fd
  obtain ⟨v,nv,ev⟩ := e.normalize fe
  have ne (i : I) : (x*(y*(z*(u*v)))) i ≠ 0 :=
    mul_ne_zero (nx i) (mul_ne_zero (ny i) (mul_ne_zero (nz i) (mul_ne_zero (nu i) (nv i))))
  have m : Five o (w / (x*(y*(z*(u*v))))) (scaled A x) (scaled B y)
      (scaled C z) (scaled D u) (scaled E v) := by
    refine ⟨ax,by',cz,du,ev,div_ne_zero target (ne o),?_⟩
    simp only [scaled_both]
    exact rel.scale ne
  exact five_lower _ m rfl

theorem live_lower (a : Spike A o) (b : Spike B o) (c : Spike C o) (d : Spike D o) (e : Spike E o)
    (target : w o ≠ 0) (rel : Relation w (A*(B*(C*(D*E))))) :
    15 ≤ (live w (A*(B*(C*(D*E))))).card := by
  let s := live w (A*(B*(C*(D*E))))
  have ho : o ∈ s := mem_live.mpr ⟨target,by
    simp only [active_mul]
    exact ⟨a.active,b.active,c.active,d.active,e.active⟩⟩
  have active (i) (m : i ∈ s) : Active A i ∧ Active B i ∧ Active C i ∧ Active D i ∧ Active E i := by
    simpa only [active_mul] using (mem_live.mp m).2
  have h := rel.trim
  simp only [part_mul] at h
  rw [← Fintype.card_coe]
  exact full_lower (a.restrictTo ho) (b.restrictTo ho) (c.restrictTo ho)
    (d.restrictTo ho) (e.restrictTo ho)
    (part_full fun _ m => (active _ m).1) (part_full fun _ m => (active _ m).2.1)
    (part_full fun _ m => (active _ m).2.2.1) (part_full fun _ m => (active _ m).2.2.2.1)
    (part_full fun _ m => (active _ m).2.2.2.2) (w := restrict s w) target h

theorem general_lower (a : Spike A o) (b : Spike B o) (c : Spike C o)
    (d : Spike D o) (e : Spike E o) (target : w o ≠ 0)
    (rel : Relation w (A*(B*(C*(D*E))))) : 15 ≤ Fintype.card I :=
  (live_lower a b c d e target rel).trans (card_le_univ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
