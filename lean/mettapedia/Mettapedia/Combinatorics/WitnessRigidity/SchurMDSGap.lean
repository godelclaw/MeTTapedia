import Mettapedia.Combinatorics.WitnessRigidity.SchurMDSShorten

/-!
# A separating cubic forces at least three new dimensions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

/-- The extra word at the target forces the product past the critical rank.
All ranks and weight assumptions refer to the same set of positions. -/
theorem Plane.gap {n : ℕ} (a : Plane A t) (ha : Full A) (b : Full B)
    (rk : dim B t = n+3) (wt : Distance B t 3) (size : n+8 ≤ t.card)
    (ho : o ∈ t) (d : Detect (A*A*A) (t.erase o) o) :
    n+6 ≤ dim (A*B) t := by
  by_contra! h
  rw [mul_comm] at h
  have g : General B t (n+2) :=
    forced_general rk b ha a.general wt (by omega)
  obtain ⟨s,se,card⟩ := exists_subset_card_eq (show n ≤ (t.erase o).card by
    rw [card_erase_of_mem ho]; omega)
  have st := se.trans (erase_subset _ _)
  have large : 8 ≤ (t \ s).card := by rw [card_sdiff_of_subset st]; omega
  have ot : o ∈ t \ s := mem_sdiff.mpr ⟨ho,fun z => notMem_erase o t (se z)⟩
  have strict := (a.down sdiff_subset (by omega : 3 ≤ (t \ s).card)).strict
    (shorten_plane g rk st card) large ot (d.shrink (erase_subset_erase _ sdiff_subset))
  rw [mul_comm] at strict
  have cmp := shorten_product g ha st card
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
