import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeInject

/-!
# Optimality on the uniform law, even for adaptive choices of linear observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {w : Table I}
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Table I →ₗ[ℝ] E}

theorem total_eq {v : Table I} (h : weights w = weights v) : total w = total v := by
  rw [← sum_weight,← sum_weight,show weight w = weight v from h]

theorem unique {v : Table I} (h : Fair w) (g : Fair v) (hw : weights w = weights v) : w = v := by
  funext x y
  rw [formula.mp h,formula.mp g,show weight w = weight v from hw]

theorem Detects.zero (h : Detects L) (hw : (L.prod weights) w = 0) : w = 0 := by
  have ha : L w = 0 := congrArg Prod.fst hw
  have hb : weights w = 0 := congrArg Prod.snd hw
  obtain ⟨t,ht,hp⟩ := perturb w
  have he : weights (flat I + t • w) = weights (flat I) := by simp [hb]
  have hg := h _ hp ((total_eq he).trans (flat_total _)) he (by simp [ha])
  have hu := unique hg (flat_fair _) he
  exact (smul_eq_zero.mp (add_eq_left.mp hu)).resolve_left ht.ne'

theorem detects_iff :
    Detects L ↔ Function.Injective (L.prod weights) := by
  constructor
  · intro h w v he
    exact sub_eq_zero.mp (h.zero (by rw [map_sub,he,sub_self]))
  intro h w _ _ hw he
  have hh : w = flat I := h (Prod.ext he hw)
  rw [hh]
  exact flat_fair _

theorem dimension (I : Type*) [Fintype I] :
    Module.finrank ℝ (Table I) = Fintype.card (Vec I) * Fintype.card (Vec I) := by
  unfold Table
  rw [Module.finrank_pi_fintype]
  simp

theorem lower [Module.Finite ℝ E] (h : Detects L) :
    Fintype.card (Window I) * 2 ≤ Module.finrank ℝ E := by
  have he := LinearMap.finrank_le_finrank_of_injective (detects_iff.mp h)
  rw [dimension,← square,Module.finrank_prod,Module.finrank_pi] at he
  exact Nat.le_of_add_le_add_right he

theorem optimal : Detects (tests (I := I)) := by
  intro w _ _ _ h
  exact BalanceTree.tests_iff.mp (h.trans (BalanceTree.tests_iff.mpr (flat_fair _)))

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
