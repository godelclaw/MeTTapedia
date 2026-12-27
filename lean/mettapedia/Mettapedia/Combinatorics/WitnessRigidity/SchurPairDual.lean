import Mettapedia.Combinatorics.WitnessRigidity.SchurPairModel

/-!
# Complementary subspaces for a nondegenerate diagonal pairing
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def perp (w : I → ℚ) (A : Code I) := A.dualAnnihilator.comap (dot w)

theorem mem_perp : x ∈ perp w A ↔ ∀ y ∈ A, tally w univ (x*y) = 0 :=
  mem_dualAnnihilator _

theorem perp_rank (ne : ∀ i, w i ≠ 0) (A : Code I) :
    Rank A + Rank (perp w A) = Fintype.card I := by
  obtain ⟨inj,surj⟩ := dot_bijective ne
  have eq := (equivMapOfInjective (dot w) inj (perp w A)).finrank_eq
  unfold perp at eq ⊢
  rw [map_comap_eq_of_surjective surj] at eq
  unfold Rank
  rw [eq,Subspace.finrank_add_finrank_dualAnnihilator_eq,finrank_pi]

theorem perp_perp (ne : ∀ i, w i ≠ 0) (A : Code I) : perp w (perp w A) = A := by
  have le : A ≤ perp w (perp w A) := by
    intro x hx
    apply mem_perp.mpr
    intro y hy
    rw [mul_comm]
    exact mem_perp.mp hy x hx
  have a := perp_rank ne A
  have b := perp_rank ne (perp w A)
  exact (same le (by omega)).symm

theorem Stable.perp (s : Stable A x) (w : I → ℚ) : Stable (SchurCode.perp w A) x := by
  intro y hy
  refine mem_perp.mpr fun z hz => ?_
  rw [mul_comm x,mul_assoc]
  exact mem_perp.mp hy _ (s _ hz)

theorem Connected.perp (c : Connected A) (ne : ∀ i, w i ≠ 0) : Connected (SchurCode.perp w A) := by
  intro x hx
  have h := hx.perp w
  rw [perp_perp ne] at h
  exact c x h

theorem perp_span (ne : ∀ i, w i ≠ 0) (h : A ≤ perp w B)
    (rk : Fintype.card I ≤ Rank A + Rank B) : A = perp w B := by
  have eq := perp_rank ne B
  exact same h (by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
