import Mettapedia.Combinatorics.WitnessRigidity.SchurPairPuncture

/-!
# A supported hyperplane forces all local pairings through one scalar
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Orth.kernel (h : Orth w univ A B) (small : dim A s ≤ delta A s + 1)
    (hx : x ∈ A) (hy : y ∈ B) (nonzero : tally w s (x*y) ≠ 0)
    (hf : f ∈ A) (vanish : tally w s (f*y) = 0) :
    ∀ g ∈ B, tally w s (f*g) = 0 := by
  let l := dot (restrict s w) (restrict s y)
  have app (v : I → ℚ) : l (restrict s v) = tally w s (v*y) := by
    change tally (restrict s w) univ (restrict s (y*v)) = _
    rw [tally_part,mul_comm]
  have sub : part (localCode A s) s ≤ part A s ⊓ l.ker := by
    refine le_inf (map_mono (cut_le A _)) ?_
    rintro _ ⟨v,hv,rfl⟩
    rw [LinearMap.mem_ker,app]
    exact h.support _ v hv y hy
  have lt : part A s ⊓ l.ker < part A s := by
    apply lt_of_le_not_ge inf_le_left
    intro inc
    have m := (inc (show restrict s x ∈ part A s from ⟨x,hx,rfl⟩)).2
    exact nonzero ((app x).symm.trans (LinearMap.mem_ker.mp m))
  have k : Rank (part A s ⊓ l.ker) < dim A s := finrank_lt_finrank_of_lt lt
  have eq := same sub (show Rank (part A s ⊓ l.ker) ≤ dim (localCode A s) s by
    rw [local_dim]; omega)
  have m : restrict s f ∈ part (localCode A s) s := by
    rw [eq]
    exact ⟨⟨f,hf,rfl⟩,LinearMap.mem_ker.mpr ((app f).trans vanish)⟩
  intro g hg
  rw [← tally_part]
  exact mem_perp.mp ((h.support s).into m) _ ⟨g,hg,rfl⟩

theorem Orth.minor (h : Orth w univ A B) (small : dim A s ≤ delta A s + 1)
    (hx : x ∈ A) (hy : y ∈ B) (nonzero : tally w s (x*y) ≠ 0)
    (hf : f ∈ A) (hg : g ∈ B) :
    tally w s (x*y) * tally w s (f*g) = tally w s (f*y) * tally w s (x*g) := by
  have vanish : tally w s ((tally w s (x*y) • f - tally w s (f*y) • x)*y) = 0 := by
    rw [sub_mul,smul_mul_assoc,smul_mul_assoc,map_sub,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  have z := h.kernel small hx hy nonzero (sub_mem (A.smul_mem _ hf) (A.smul_mem _ hx)) vanish g hg
  rw [sub_mul,smul_mul_assoc,smul_mul_assoc,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul] at z
  exact sub_eq_zero.mp z

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
