import Mettapedia.Combinatorics.WitnessRigidity.NibbleDecay

/-!
# Balancing cumulative marking probability and collision loss
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


open Filter Topology

def duration (k : ℕ) (η : ℝ) := 1/(η/8)^k

theorem duration_pos (k : ℕ) (hp : 0 < η) : 0 < duration k η := by
  unfold duration
  positivity

theorem schedule (hk : 0 < k) (hp : 0 < η) :
    ∃ (t : ℕ) (ε : ℝ), 0 < t ∧ 0 < ε ∧ t*ε = duration k η ∧
      target k ε t + k*t*ε^2 ≤ η/4 := by
  obtain ⟨t,ht⟩ := exists_nat_gt ((k:ℝ)*(duration k η)^2/(η/8))
  have hd := duration_pos k hp
  have ht' : 0 < (t:ℝ) := lt_trans (by positivity) ht
  let ε := duration k η / (t:ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have hh : t*ε = duration k η := mul_div_cancel₀ _ ht'.ne'
  have hg : target k ε t < η/8 := by
    apply target_small hk he.le (by positivity)
    rw [hh,duration,div_mul_cancel₀ _ (by positivity)]
  have hw : (k:ℝ)*t*ε^2 ≤ η/8 := by
    apply le_of_mul_le_mul_right _ ht'
    have h := (div_lt_iff₀ (by positivity : 0 < η/8)).mp ht
    rw [← hh] at h
    linarith
  exact ⟨t,ε,by exact_mod_cast ht',he,hh,by linarith⟩

theorem parameters (hk : 0 < k) (hp : 0 < η) :
    ∃ (b : ℝ) (t : ℕ) (ε : ℝ), 0 < b ∧ 0 < t ∧ 0 < ε ∧
      t*ε = duration k η ∧ ∀ δ : ℝ, 0 ≤ δ → δ < b → miss k δ ε t ≤ η/2 := by
  obtain ⟨t,ε,ht,he,hd,hm⟩ := schedule hk hp
  have hh := Metric.continuousAt_iff.mp
    ((error_continuous k t ε).continuousAt (x := 0)) (η/4) (by positivity)
  obtain ⟨b,hb,hb'⟩ := hh
  refine ⟨b,t,ε,hb,ht,he,hd,fun δ hδ hδ' => ?_⟩
  have hg := hb' (x := δ) (by simpa [Real.dist_eq,abs_of_nonneg hδ] using hδ')
  rw [Real.dist_eq,error_zero,sub_zero] at hg
  unfold miss
  linarith [(le_abs_self (error k ε δ t)).trans hg.le]

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
