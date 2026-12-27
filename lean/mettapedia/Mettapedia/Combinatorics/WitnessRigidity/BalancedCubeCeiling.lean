import Mettapedia.Combinatorics.WitnessRigidity.BalancedCubeMass

/-!
# The ceiling of the average branch size and zero-score rigidity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
open Finset JointTest FairCube BalanceTree RootPacking
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {k : ℕ} {d : Vertex I → I}
    {T : Vertex I → Finset (Vec I)}
variable {J : Type*} [Fintype J] {V : J → I × Vec I × Vec I} {C : ℝ}

theorem trivial_bound (i : I) : Supported I (Fintype.card (Half i)) := by
  have hn := Fintype.card_pos_iff.mpr (Nonempty.intro i)
  have he := half_count i
  unfold Supported
  by_cases hh : Fintype.card I = 1
  · have hs : Fintype.card (Vec I) = 2 := by simp [hh]
    rw [hh,one_mul]
    omega
  · exact le_trans (show Fintype.card (Vec I) - 1 ≤ 2 * Fintype.card (Half i) by omega)
      (Nat.mul_le_mul_right _ (by omega))

theorem rigid {v w : Table I} (h : distance v w ≤ 0) : v = w := by
  funext x y
  have he : |v x y - w x y| ≤ distance v w := by
    refine le_trans (single_le_sum (f := fun z => |v x z - w x z|)
      (fun z _ => abs_nonneg _) (mem_univ y)) ?_
    exact single_le_sum (f := fun a => ∑ z, |v a z - w a z|)
      (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _)) (mem_univ x)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (he.trans h))

theorem correct (h : Robust V C) : Correct V := by
  intro v hv ht hd he
  obtain ⟨w,hw,hc⟩ := h v hv ht hd
  have hh : score V v = 0 := by
    apply sum_eq_zero
    intro j _
    have hl := congrArg Prod.fst (congrFun he j)
    have hr := congrArg Prod.snd (congrFun he j)
    simp only [checks] at hl hr
    rw [defect,hl,hr,(flat_fair I _ _ _).1,(flat_fair I _ _ _).2]
    simp
  rw [hh,mul_zero] at hc
  rwa [rigid hc]

variable (I) [Nonempty I]

theorem exists_quota : ∃ k, Supported I k := ⟨_,trivial_bound (Classical.arbitrary I)⟩

def quota := Nat.find (exists_quota I)

theorem fits : Supported I (quota I) := Nat.find_spec (exists_quota I)

theorem quota_le (h : Supported I k) : quota I ≤ k := Nat.find_min' (exists_quota I) h

theorem half_bound : 2 * quota I ≤ Fintype.card (Vec I) := by
  let i := Classical.arbitrary I
  have hh := quota_le I (trivial_bound i)
  have h₀ := half_count i
  omega

theorem many : 1 < Fintype.card (Vec I) := by
  have hn := Fintype.card_pos (α := I)
  simp [one_lt_pow₀ (show 1 < (2 : ℕ) by decide) hn.ne']

theorem quota_pos : 0 < quota I := by
  have h := fits I
  unfold Supported at h
  have hm := many I
  by_contra! h₁
  rw [Nat.eq_zero_of_le_zero h₁,mul_zero] at h
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
