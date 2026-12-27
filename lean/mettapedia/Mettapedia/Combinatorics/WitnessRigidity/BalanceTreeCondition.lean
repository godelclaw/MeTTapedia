import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeDistance

/-!
# Every minimum schedule has a positive nearly invisible perturbation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable {J : Type*} [Fintype I] [Fintype J] {w : Table I} {R : Schedule I J}
variable {e : J} {s : Finset (Site I)} {a : ℝ} {u : Table I}

omit [Fintype I] in
theorem fair_shift (hw : Fair w) (hu : Fair u) (a : ℝ) : Fair (w - a • u) := by
  apply fair_iff.mpr
  intro i x y
  simp only [Pi.sub_apply,Pi.smul_apply,fair_iff.mp hw i x y,fair_iff.mp hu i x y]

omit [Fintype I] in
theorem cost_scale (hu : Fair u) (ha : 0 ≤ a) (R : Schedule I J) (w : Table I) :
    cost R (u + a • w) = a * cost R w := by
  simp only [cost,map_add,map_smul,gradients_zero R hu,zero_add,Pi.smul_apply,smul_eq_mul,
    abs_mul,abs_of_nonneg ha,mul_sum]

theorem perturb_along (v : Table I) :
    ∃ t : ℝ, 0 < t ∧ ∃ u, Fair u ∧ Positive (u + t • v) ∧
      weights (u + t • v) = weights (flat I) := by
  obtain ⟨t,ht,hp⟩ := BalanceTree.perturb (v - balance v)
  let u := flat I - t • balance v
  have hu : Fair u := fair_shift (flat_fair _) (is_fair _) _
  have he : flat I + t • (v - balance v) = u + t • v := by
    unfold u
    rw [smul_sub]
    abel
  rw [he] at hp
  have hw : weights (u + t • v) = weights (flat I) := by
    rw [← he,map_add,map_smul,map_sub,show weights (balance v) =
      weights v from preserves _,sub_self,smul_zero,add_zero]
  exact ⟨t,ht,u,hu,hp,hw⟩

theorem Cut.perturb (h : Cut R.start R.finish color e s) :
    ∃ v, Positive v ∧ total v = 1 ∧ weights v = weights (flat I) ∧ 0 < cost R v ∧
      ∀ w, Fair w → s.card * cost R v ≤ distance v w := by
  obtain ⟨t,ht,u,hu,hp,hw⟩ := perturb_along (mark s)
  have hc : cost R (u + t • mark s) = t := by rw [cost_scale hu ht.le,h.cost_one,mul_one]
  refine ⟨_,hp,(total_eq hw).trans (flat_total _),hw,hc.symm ▸ ht,fun w hw => ?_⟩
  rw [hc]
  exact far h.inside h.small hu hw

theorem unstable (h : Detects (gradients R)) (hn : Fintype.card J = Fintype.card (Window I) * 2)
    (hp : 1 < Fintype.card (Vec I)) :
    ∃ v, Positive v ∧ total v = 1 ∧ weights v = weights (flat I) ∧ 0 < cost R v ∧
      ∀ w, Fair w → (size I - 1) * cost R v ≤ (Fintype.card I : ℝ) * distance v w := by
  obtain ⟨e,s,hs,hc⟩ := large h hn hp
  obtain ⟨v,hv,ht,hw,he,hf⟩ := hs.perturb
  refine ⟨v,hv,ht,hw,he,fun w h => ?_⟩
  have hb : size I - 1 ≤ (Fintype.card I : ℝ) * s.card := by
    unfold size
    rw [sub_le_iff_le_add]
    exact_mod_cast (show Fintype.card (Vec I) ≤ Fintype.card I * s.card + 1 by omega)
  refine (mul_le_mul_of_nonneg_right hb he.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf w h) (by positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
