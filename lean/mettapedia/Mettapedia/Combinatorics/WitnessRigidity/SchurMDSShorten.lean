import Mettapedia.Combinatorics.WitnessRigidity.SchurMDSDependence

/-!
# Shortening preserves general position and bounds the product rank
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem General.cut {m n : ℕ} (a : General A t (n+m)) (st : s ⊆ t) (size : s.card = n) :
    General (SchurCode.cut A s) (t \ s) m := by
  intro u ut bound
  have d : Disjoint s u := disjoint_left.mpr fun _ h k => (mem_sdiff.mp (ut k)).2 h
  have eq := dim_union A s u
  rw [a _ (union_subset st (ut.trans sdiff_subset))
    (by rw [card_union_of_disjoint d]; omega),card_union_of_disjoint d,
    a _ st (by omega)] at eq
  exact (Nat.add_left_cancel eq).symm

theorem dim_shorten (A : Code I) (st : s ⊆ t) :
    dim A s + dim (cut A s) (t \ s) = dim A t := by
  rw [← dim_union,union_sdiff_of_subset st]

theorem shorten_plane {n : ℕ} (a : General A t (n+2)) (rk : dim A t = n+3)
    (st : s ⊆ t) (size : s.card = n) : Plane (cut A s) (t \ s) := by
  have eq := dim_shorten A st
  rw [a _ st (by omega),size,rk] at eq
  exact ⟨a.cut st size,Nat.add_left_cancel eq⟩

theorem shorten_product {n : ℕ} (a : General A t (n+2)) (b : Full B)
    (st : s ⊆ t) (size : s.card = n) :
    n + dim (cut A s * B) (t \ s) ≤ dim (A*B) t := by
  have ge := dim_product b A s
  rw [mul_comm,a _ st (by omega),size] at ge
  rw [← dim_shorten _ st]
  exact Nat.add_le_add ge (dim_bound (cut_mul A B s) _)

theorem Plane.down (a : Plane A t) (st : s ⊆ t) (size : 3 ≤ s.card) : Plane A s :=
  ⟨a.general.sub st,le_antisymm ((dim_mono A st).trans a.rank.le) (a.general.lower size st)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
