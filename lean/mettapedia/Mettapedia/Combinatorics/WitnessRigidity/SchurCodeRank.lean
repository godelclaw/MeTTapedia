import Mettapedia.Combinatorics.WitnessRigidity.SchurCodeModel

/-!
# Rank calculations for images and intersections
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable [Fintype I]

theorem rank_top (I : Type*) [Fintype I] : Rank (⊤ : Code I) = Fintype.card I := by
  rw [Rank,finrank_top,finrank_pi]

theorem rank_le (A : Code I) : Rank A ≤ Fintype.card I := by
  simpa only [Rank,finrank_pi] using A.finrank_le

theorem mono (h : A ≤ B) : Rank A ≤ Rank B := finrank_mono h

theorem same (h : A ≤ B) (d : Rank B ≤ Rank A) : A = B := by
  by_contra e
  exact Nat.not_lt_of_le d (finrank_lt_finrank_of_lt (lt_of_le_of_ne h e))

theorem image_rank {V : Type*} [AddCommGroup V] [Module ℚ V]
    (p : (I → ℚ) →ₗ[ℚ] V) (A : Code I) :
    finrank ℚ (A.map p) + Rank (A ⊓ LinearMap.ker p) = Rank A := by
  have eq := LinearMap.finrank_range_add_finrank_ker (p.domRestrict A)
  rw [LinearMap.range_domRestrict] at eq
  have iso := comapSubtypeEquivOfLe (show A ⊓ LinearMap.ker p ≤ A from inf_le_left)
  have ker : (p.domRestrict A).ker = (A ⊓ LinearMap.ker p).comap A.subtype := by
    ext x
    exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩
  rwa [ker,iso.finrank_eq] at eq

theorem rank_transfer (p : (I → ℚ) →ₗ[ℚ] (I → ℚ)) (S T : Code I) :
    Rank (S ⊓ T.comap p) + Rank (S.map p ⊔ T) = Rank S + Rank T := by
  have e : (S ⊓ T.comap p) ⊓ p.ker = S ⊓ p.ker := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by
      change p x ∈ T
      rw [LinearMap.mem_ker.mp h.2]
      exact T.zero_mem⟩,h.2⟩⟩
  have h := finrank_sup_add_finrank_inf_eq (S.map p) T
  rw [map_inf_eq_map_inf_comap] at h
  have a := image_rank p (S ⊓ T.comap p)
  rw [e] at a
  have b := image_rank p S
  unfold Rank at *
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
