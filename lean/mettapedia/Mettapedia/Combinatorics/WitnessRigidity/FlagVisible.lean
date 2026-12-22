import Mettapedia.Combinatorics.WitnessRigidity.FlagRefine

/-!
# Distinctions exposed by one additional scalar

The dimension seen on S modulo K is dim S − dim (S ∩ K).
Adding a scalar increases it by at most one. Conversely restricting
the input to the kernel of a scalar decreases it by at most one.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Flag
open Finset Module
open scoped Classical

abbrev F := ZMod 3
variable {V Y Z : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  {S T K : Submodule F V} {f : V → Y} {g : V → Z}

def visible (S K : Submodule F V) := finrank F S - finrank F (S ⊓ K : Submodule F V)

def Wide (K : Submodule F V) (f : V → Y) : Prop :=
  ∀ S : Submodule F V, 2 ^ visible S K ≤ #((Peirce.points S).image f)

theorem cut (S : Submodule F V) (l : V →ₗ[F] F) :
    finrank F S ≤ finrank F (S ⊓ l.ker : Submodule F V) + 1 := by
  have t := Submodule.finrank_sup_add_finrank_inf_eq S l.ker
  have v := Submodule.finrank_le (S ⊔ l.ker)
  have w := l.finrank_range_add_finrank_ker
  have q := Submodule.finrank_le l.range
  rw [Module.finrank_self] at q
  omega

theorem restrict (S K : Submodule F V) (l : V →ₗ[F] F) :
    visible S K ≤ visible (S ⊓ l.ker) K + 1 := by
  have h := cut S l
  have t := Submodule.finrank_mono (show (S ⊓ l.ker) ⊓ K ≤ S ⊓ K from
    inf_le_inf_right _ inf_le_left)
  unfold visible
  omega

theorem reveal (S K : Submodule F V) (l : V →ₗ[F] F) :
    visible S (K ⊓ l.ker) ≤ visible S K + 1 := by
  have h := cut (S ⊓ K) l
  unfold visible
  rw [← inf_assoc]
  omega

theorem direction {l : V →ₗ[F] F} (h : visible S K < visible S (K ⊓ l.ker)) :
    ∃ d ∈ S, d ∈ K ∧ l d ≠ 0 := by
  by_contra! p
  have t : S ⊓ K ≤ l.ker := fun d i => LinearMap.mem_ker.mpr (p d i.1 i.2)
  unfold visible at h
  rw [← inf_assoc,inf_eq_left.mpr t] at h
  exact lt_irrefl _ h

theorem start (f : V → Y) : Wide ⊤ f := by
  intro S
  rw [visible,inf_eq_left.mpr (le_top : S ≤ ⊤),tsub_self,pow_zero]
  exact card_pos.mpr ⟨_,mem_image_of_mem _ (Peirce.mem_points.mpr S.zero_mem)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Flag
