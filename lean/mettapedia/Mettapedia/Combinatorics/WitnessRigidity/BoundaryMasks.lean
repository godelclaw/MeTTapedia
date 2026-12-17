import Mettapedia.Combinatorics.WitnessRigidity.BoundaryFirst

/-!
# Submodularity for weighted affine readings

For two masks covering the table, count the readings on the table
and the readings on the intersection against the two local dimensions.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


omit [Fintype ι] [DecidableEq ι] in
def mask (g : Finset ι → F) : (Finset ι → F) →ₗ[F] (Finset ι → F) where
  toFun u := u*g
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := smul_mul_assoc _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem map_readings (f g : Finset ι → F) :
    (readings f).map (mask g) = readings (f*g) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_,⟨u,l,rfl⟩,rfl⟩
    exact ⟨u,l,mul_right_comm f g u⟩
  rintro _ ⟨u,l,rfl⟩
  exact ⟨_,⟨u,l,rfl⟩,mul_right_comm f u g⟩

abbrev vanishOn (f g : Finset ι → F) := readings f ⊓ LinearMap.ker (mask g)

omit [DecidableEq ι] in
theorem mask_dim (f g : Finset ι → F) :
    finrank F (readings (f*g)) + finrank F (vanishOn f g) = finrank F (readings f) := by
  rw [← map_readings]
  exact rank_nullity (readings f) (mask g)

omit [DecidableEq ι] in
theorem submodular (f : Finset ι → F) (cover : ∀ x, g x ≠ 0 ∨ h x ≠ 0) :
    finrank F (readings f) + finrank F (readings (f*(g*h))) ≤
      finrank F (readings (f*g)) + finrank F (readings (f*h)) := by
  have z : vanishOn f g ⊓ vanishOn f h = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro u ⟨a,b⟩
    funext x
    rcases cover x with l|l
    · exact (mul_eq_zero.mp (show u x * g x = 0 from congrFun (LinearMap.mem_ker.mp a.2) x)).resolve_right l
    exact (mul_eq_zero.mp (show u x * h x = 0 from congrFun (LinearMap.mem_ker.mp b.2) x)).resolve_right l
  have inc : vanishOn f g ⊔ vanishOn f h ≤ vanishOn f (g*h) := by
    apply sup_le
    · intro u e
      have a : u*g = 0 := LinearMap.mem_ker.mp e.2
      exact ⟨e.1,LinearMap.mem_ker.mpr (show u*(g*h) = 0 by rw [← mul_assoc,a,zero_mul])⟩
    intro u e
    have a : u*h = 0 := LinearMap.mem_ker.mp e.2
    exact ⟨e.1,LinearMap.mem_ker.mpr (show u*(g*h) = 0 by rw [mul_left_comm,a,mul_zero])⟩
  have d := Submodule.finrank_sup_add_finrank_inf_eq (vanishOn f g) (vanishOn f h)
  rw [z,Submodule.finrank_eq_zero.mpr rfl] at d
  have := Submodule.finrank_mono inc
  have := mask_dim f g
  have := mask_dim f h
  have := mask_dim f (g*h)
  omega

theorem dimension_min (ord : Vanishes f n) (pos : 0 < weight f) :
    1+n ≤ finrank F (readings f) := by
  obtain ⟨Y,p⟩ := exists_pivot (weight_pos.mp pos)
  rw [dimension p]
  have := p.le ord
  omega

theorem pivot_exact (ord : Vanishes f n) (pos : 0 < weight f) (low : weight f < 2 * 2^n) :
    ∃ Y, Pivot f Y ∧ Y.card = n := by
  obtain ⟨Y,p⟩ := exists_pivot (weight_pos.mp pos)
  have := p.le ord
  refine ⟨Y,p,?_⟩
  by_contra v
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ Y.card by omega)
  rw [pow_succ] at e
  have := p.minimum
  omega

theorem dimension_cap (ord : Vanishes f n) (pos : 0 < weight f)
    (low : 2*weight f ≤ 3*2^n) :
    finrank F (readings f) ≤ 1+n+2 ∧
    (2*weight f < 3*2^n → finrank F (readings f) ≤ 1+n+1) ∧
    (weight f ≤ 2^n → finrank F (readings f) ≤ 1+n) := by
  obtain ⟨Y,p,rfl⟩ := pivot_exact ord pos (by omega)
  rw [dimension p]
  have w := basic p
  have d : rank f Y ≤ 2 := by
    by_contra! no
    have h := (tariff_mono (show 3 ≤ rank f Y by omega)).trans w
    rw [tariff_small (by decide),charge_le] at h
    norm_cast at h
    omega
  rw [tariff_small (show rank f Y ≤ 3 by omega),charge_le] at w
  norm_cast at w
  change _ ≤ _ ∧ (_ → 1 + (Y.card + rank f Y) ≤ _) ∧ (_ → 1 + (Y.card + rank f Y) ≤ _)
  have a : 0 < 2^Y.card := by positivity
  have e : finrank F (residualSpace f Y) = rank f Y := rfl
  constructor
  · omega
  constructor
  · intro l
    by_contra! no
    rw [show rank f Y = 2 by omega] at w
    omega
  intro l
  by_contra! no
  have := Nat.mul_le_mul_right (2^Y.card) (show 5 ≤ rank f Y + 4 by omega)
  omega

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
