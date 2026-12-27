import Mettapedia.Combinatorics.WitnessRigidity.SchurSquarePlane

/-!
# A product of dimension five forces a square of dimension five
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Plane.square_away (a : Plane A t) (b : Plane B t) (st : s ⊆ t) (size : s.card = 2)
    (many : 5 ≤ t.card) (small : dim (A*B) t ≤ 5) (us : u ⊆ t \ s) :
    dim (A*A) u ≤ 5 := by
  obtain ⟨x,hx,nx⟩ := a.form st size
  obtain ⟨y,hy,ny⟩ := b.form st size
  have eq := a.fill b st size many small hx nx
  have back := b.fill a st size many (by rwa [mul_comm]) hy ny
  rw [mul_comm B A] at back
  have ut : u ⊆ t := us.trans sdiff_subset
  have e := back.trans eq.symm
  have p := le_antisymm (part_down e.le ut) (part_down e.ge ut)
  have f : part (SchurCode.scaled (A*A) y) u = part (SchurCode.scaled (B*A) x) u := by
    rw [scaled_mul,scaled_mul,part_mul,part_mul,p]
  have z : dim (SchurCode.scaled (A*A) y) u = dim (SchurCode.scaled (B*A) x) u := congrArg Rank f
  rw [dim_scaled_on _ (fun i hi => ny i (us hi)),dim_scaled_on _ (fun i hi => nx i (us hi)),
    mul_comm B A] at z
  exact z.le.trans ((dim_mono _ ut).trans small)

theorem Plane.square_rank (a : Plane A t) (b : Plane B t) (many : 8 ≤ t.card)
    (small : dim (A*B) t ≤ 5) : dim (A*A) t = 5 := by
  refine le_antisymm ?_ (a.general.square.lower (by omega) Subset.rfl)
  by_contra! h
  obtain ⟨u,ut,free,card⟩ := get_free (A*A) h
  obtain ⟨s,sub,size⟩ := exists_subset_card_eq (show 2 ≤ (t \ u).card by
    rw [card_sdiff_of_subset ut]; omega)
  have le := a.square_away b (sub.trans sdiff_subset) size (by omega) small
    (show u ⊆ t \ s from fun i hi => mem_sdiff.mpr ⟨ut hi,
      fun z => (mem_sdiff.mp (sub z)).2 hi⟩)
  rw [free,card] at le
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
