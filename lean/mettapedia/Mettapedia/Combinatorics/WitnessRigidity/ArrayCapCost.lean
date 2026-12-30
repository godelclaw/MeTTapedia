import Mettapedia.Combinatorics.WitnessRigidity.ArrayScalePairs
import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapThreshold

/-!
# Paying for all singletons preserves the leading term at fixed capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

open Real Filter Topology
open ArrayScale (factor pairPrice)
variable {x y z a c C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


def spend (n k : ℕ) := pairMinimum (Fin n) k + n

theorem affordable (hk : 2 ≤ k) (hn : 2 ≤ n) : Possible (spend n k) k n := by
  obtain ⟨G,hg,he,hw⟩ := pair_min (I := Fin n) (by simpa) hk
  let A := univ.image (fun i : Fin n => ({i} : Finset _))
  let V := G ∪ A
  have ha (i : Fin n) : ({i} : Finset _) ∈ V :=
    mem_union_right _ (mem_image_of_mem (fun i : Fin n => ({i} : Finset _)) (mem_univ i))
  refine ⟨Fin n,inferInstance,V,Fintype.card_fin _,⟨?_,?_,?_⟩,?_⟩
  · intro i j hh
    by_contra hp
    have := (deficit_iff.mp (show Deficit V i j from ⟨hp,hh.le⟩)).2 _ (ha i) (by simp)
    exact hp (mem_singleton.mp this).symm
  · intro i j
    by_cases h : i = j
    · exact ⟨_,ha i,by simp [h]⟩
    obtain ⟨T,ht,hh⟩ := hg i j h
    exact ⟨_,mem_union_left _ ht,hh⟩
  · intro T ht
    rcases mem_union.mp ht with h|h
    · exact hw _ h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [card_singleton]
    omega
  apply (card_union_le G A).trans
  unfold spend
  rw [he]
  exact Nat.add_le_add_left (card_image_le.trans_eq (by simp)) _

theorem spend_rate (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => (spend n k:ℝ)/(n:ℝ)^2) atTop (𝓝 (factor k/(k:ℝ)^2)) := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh := ArrayScale.pair_limit (N := id) (W := fun _ => k)
    (hc.atTop_div_const hp) ((eventually_ge_atTop (2:ℕ)).mono fun _ h => ⟨h,hk⟩)
  have he : Tendsto (fun n => pairPrice n k) atTop (𝓝 (factor k)) := by
    simpa using hh.add_const (factor k)
  have ht := (he.div_const ((k:ℝ)^2)).add (tendsto_inv_atTop_zero.comp hc)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,spend,Nat.cast_add,pairPrice,density,ratio]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
