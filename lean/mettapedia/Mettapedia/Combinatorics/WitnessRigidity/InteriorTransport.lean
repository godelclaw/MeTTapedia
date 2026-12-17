import Mettapedia.Combinatorics.WitnessRigidity.InteriorPieces

/-!
# Affine transport preserves the rank of an invertible code
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


variable {J : Type*} [Fintype J] [DecidableEq J] {q : Finset ι → Finset J}

omit [Fintype J] [DecidableEq ι] in
def direct (q : Finset ι → Finset J) : (Finset ι → F) →ₗ[F] (Finset J → F) where
  toFun := transfer q
  map_add' _ _ := funext fun _ => sum_add_distrib
  map_smul' _ _ := funext fun _ => by simp [transfer,mul_sum]

omit [DecidableEq ι] in
theorem transported (a : AffineOnSupport f q) :
    finrank F (readings (transfer q f)) ≤ finrank F (readings f) := by
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le (direct q) (readings f))
  rintro _ ⟨h,⟨c,b,e⟩,rfl⟩
  choose L d t using a
  let g (x) := c + ∑ j, L j x * b j
  have lg : LinearForm g := (LinearForm.const c).add
    (LinearForm.sum (U := univ) (u := fun j x => L j x * b j) (fun j _ => (d j).mul_right _))
  refine ⟨_,⟨g,lg,rfl⟩,?_⟩
  change transfer q (f*g) = transfer q f*h
  ext y
  rw [Pi.mul_apply,transfer,transfer,sum_mul]
  apply sum_congr rfl
  intro x hx
  by_cases z : f x = 0
  · simp [z]
  simp only [Pi.mul_apply,g,← (mem_filter.mp hx).2,e,fun j => (t j x z).symm]
  simp [bit,ite_mul,sum_ite_mem]

theorem realization_rank {k : Finset J → Finset ι} {G : Finset J → F}
    (a : SignCode.Realizes G f q k) :
    finrank F (readings (twist f)) = finrank F (readings G) := by
  apply le_antisymm
  · rw [← a.inv]
    exact transported a.backward
  rw [← a.value]
  exact transported (a.forward.mono (fun x hx => (twist_ne ..).mp hx))

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
