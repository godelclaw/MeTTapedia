import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderUnitHeight

/-!
# Bounding both price tables in the unit interval in absolute value leaves the test length unbounded
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

variable {G : Paths} {l x y u w V Z H L : ℕ}

theorem consecutive {t : ℕ} (ht : 2 ≤ t) (hH : 0 < H) :
    Necessary (2*t-1) H (2*t*t*H-t) := by
  have hh : t ≤ t*H := Nat.le_mul_of_pos_right _ hH
  have hc : (t*H-1).Coprime (t*H) :=
    (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
  refine lower ht ht (l := 0) (by omega) (by omega) (by omega) (by omega) hc ?_ le_rfl ?_ ?_
  · simpa only [zero_add] using Nat.sub_le (t*H) 1
  · rw [Nat.sub_zero,add_mul]; omega
  rw [zero_add,Nat.mul_sub,mul_one]
  have hv := Nat.le_mul_of_pos_left (t*H) (by omega : 0 < t)
  rw [show 2*t*t*H = 2*(t*(t*H)) by ring]
  omega

theorem bounded_real (m : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (R : X → X → Prop) (c p : X → X → ℝ),
      Fintype.card X = 3 ∧ (∀ i, R i i) ∧ Normal c ∧ Normal p ∧
      (∀ i j, R i j → |c i j| ≤ 1 ∧ |p i j| ≤ 1) ∧
      Checks R c R p m ∧ ¬ Refines R c R p := by
  let H := m+1
  have hH : 0 < H := by unfold H; omega
  obtain ⟨X,fin,R,c,p,hn,hr,hc,hp,hi,hj,hf,hl⟩ :=
    consecutive (le_rfl : 2 ≤ 2) hH
  let a := (H:ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hb (q : X → X → ℝ) (h : integral R q H) (i j : X) (hg : R i j) :
      |adjust q a 0 i j| ≤ 1 := by
    simp only [adjust,Pi.zero_apply,sub_self,add_zero,abs_mul,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (h i j hg).2 ha.le).trans_eq
      (inv_mul_cancel₀ (by positivity))
  refine ⟨X,fin,R,adjust c a 0,adjust p a 0,hn,hr,hc.adjusted _ _,hp.adjusted _ _,
    fun i j hg => ⟨hb _ hi i j hg,hb _ hj i j hg⟩,?_,?_⟩
  · intro k hk x y hbal hs
    have hu := (adjusted_iff ha hbal).mp hs
    apply (adjusted_iff ha hbal).mpr
    refine ⟨hu.1,le_of_not_gt (fun he => ?_)⟩
    have := hl k ⟨x,y,hbal,hu,he⟩
    unfold H at this
    omega
  intro h
  exact hf fun k x y hbal hs =>
    (adjusted_iff ha hbal).mp (h k x y hbal ((adjusted_iff ha hbal).mpr hs))

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
