import Mettapedia.Combinatorics.WitnessRigidity.SchurSquareCubic

/-!
# Eight points, a target and a separating cubic
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Plane.no_spike (a : Plane A t) (many : 8 ≤ t.card)
    (small : dim (A*A) t ≤ 5) (ho : o ∈ t) : ¬Detect (A*A*A) (t.erase o) o := by
  rintro ⟨z,hz,nz⟩
  obtain ⟨hc,zero⟩ := mem_cut.mp hz
  have large : 7 ≤ (t.erase o).card := by rw [card_erase_of_mem ho]; omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (t.erase o).card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((t.erase o).erase i).card by
    rw [card_erase_of_mem hi]; omega)
  obtain ⟨ji,ht⟩ := mem_erase.mp hj
  have it := mem_of_mem_erase hi
  have jt := mem_of_mem_erase ht
  obtain ⟨f,d,nf⟩ := a.divide (by omega) small it jt ji.symm
  obtain ⟨x,hx,xi,xj⟩ := a.units it jt ji.symm
  obtain ⟨y,hy,yj,yi⟩ := a.units jt it ji
  obtain ⟨w,hw,eq⟩ := d.shorten hx xi xj hy yj yi hc (zero _ hi) (zero _ ht)
  let s := t.erase o \ {i,j}
  have sub : s ⊆ t := sdiff_subset.trans (erase_subset _ _)
  have size : 5 ≤ s.card := by
    have le : ({i,j} : Finset I) ⊆ t.erase o := insert_subset hi (singleton_subset_iff.mpr ht)
    have pair : ({i,j} : Finset I).card = 2 := by simp [ji.symm]
    unfold s
    rw [card_sdiff_of_subset le,pair]
    omega
  have e : dim (A*A) s = dim (A*A) t :=
    le_antisymm (dim_mono _ sub) (small.trans (a.general.square.lower size sub))
  have vanish : ∀ k ∈ s, w k = 0 := by
    intro k hk
    have v := (eq k (sub hk)).symm.trans (zero k (mem_sdiff.mp hk).1)
    exact (mul_eq_zero.mp v).resolve_left (nf k (mem_sdiff.mpr ⟨sub hk,(mem_sdiff.mp hk).2⟩))
  exact nz (by rw [eq o ho,zero_of_dim sub e hw vanish o ho,mul_zero])

theorem Plane.strict (a : Plane A t) (b : Plane B t) (many : 8 ≤ t.card)
    (ho : o ∈ t) (d : Detect (A*A*A) (t.erase o) o) : 6 ≤ dim (A*B) t := by
  by_contra! h
  exact a.no_spike many (a.square_rank b many (by omega)).le ho d

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
