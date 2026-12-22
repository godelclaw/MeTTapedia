import Mettapedia.Combinatorics.WitnessRigidity.PlaneSquares

/-!
# Refinement by one or two new coordinates on every subspace
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Plane
open Finset Module Peirce Mettapedia.Combinatorics.WitnessRigidity.Flag
open scoped Classical

variable {V Y Z : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  {K T S : Submodule F V} {f : V → Y} {g : V → Z}

theorem ranks (a : T ≤ K) (S : Submodule F V) :
    visible S T + finrank F T = visible S K + finrank F ((S ⊓ K) ⊔ T : Submodule F V) := by
  have t := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ K) T
  rw [inf_assoc,inf_eq_right.mpr a] at t
  have u := Submodule.finrank_mono (inf_le_left : S ⊓ T ≤ S)
  have v := Submodule.finrank_mono (inf_le_left : S ⊓ K ≤ S)
  unfold visible
  omega

theorem jump (a : T ≤ K) (s : finrank F K ≤ finrank F T + 2)
    (u : Wide K f) (p : Blind K f) (q : Blind T g) (r : Refines g f)
    (one : ∀ d ∈ K, d ∉ T → Gain g d)
    (two : finrank F K = finrank F T + 2 →
      ∀ x (A : Finset Z), (∀ d ∈ K, g (x+d) ∈ A) → 4 ≤ #A) :
    Wide T g := by
  intro S
  have b := ranks a S
  have i : (S ⊓ K) ⊔ T ≤ K := sup_le inf_le_right a
  have m := Submodule.finrank_mono i
  by_cases z : visible S T ≤ visible S K
  · exact (Nat.pow_le_pow_right (by decide) z).trans ((u S).trans (r.mono S))
  by_cases w : visible S T ≤ visible S K + 1
  · have d : ¬S ⊓ K ≤ T := by
      intro h
      rw [sup_eq_right.mpr h] at b
      omega
    obtain ⟨x,l,n⟩ := Set.not_subset.mp (show ¬(↑(S ⊓ K : Submodule F V) : Set V) ⊆ T from d)
    have j := Nat.pow_le_pow_right (by decide : 0 < 2) w
    rw [pow_succ] at j
    exact j.trans (u.double p r l.1 l.2 (one _ l.2 n))
  have e : (S ⊓ K) ⊔ T = K := Submodule.eq_of_le_of_finrank_le i (by omega)
  have y : visible S T = visible S K + 2 := by omega
  rw [y,pow_add]
  apply (Nat.mul_le_mul_right _ (u S)).trans
  apply r.uniform
  intro x l
  apply two (by omega) x
  intro d h
  obtain ⟨v,j,t,k,rfl⟩ := Submodule.mem_sup.mp (e.symm ▸ h : d ∈ (S ⊓ K) ⊔ T)
  rw [← add_assoc,q _ _ k]
  exact mem_image_of_mem _ (mem_filter.mpr
    ⟨mem_points.mpr (S.add_mem (mem_points.mp l) j.1),p _ _ j.2⟩)

end Mettapedia.Combinatorics.WitnessRigidity.Plane
