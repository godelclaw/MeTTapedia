import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleRealize

/-!
# The exact coefficient at every finite positive intensity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


theorem crossover (ha : 0 < α)
    (hx : Tendsto (fun i => ratio (N i) (W i)) atTop atTop)
    (hl : Tendsto (fun i => intensity (N i) (W i)) atTop (𝓝 α))
    (hf : ∀ᶠ i in atTop, 2 ≤ N i ∧ 2 ≤ W i) :
    Tendsto (fun i => optimum (N i) (W i)) atTop (𝓝 (curve α)) := by
  refine tendsto_order.mpr ⟨fun _ h => ArraySpread.lower ha.le h hx hl hf,?_⟩
  intro C hc
  obtain ⟨β,B,hb,hh⟩ := neighborhood ha hc
  filter_upwards [hf,hx.eventually_gt_atTop B,
    hl.eventually (lt_mem_nhds (half_lt_self ha)),hl.eventually (gt_mem_nhds hb)]
    with i hi hd h₁ h₂
  exact hh _ _ hi.1 hi.2 hd (le_of_lt h₁) (le_of_lt h₂)

theorem golden_ratio
    (hx : Tendsto (fun i => ratio (N i) (W i)) atTop atTop)
    (hl : Tendsto (fun i => intensity (N i) (W i)) atTop (𝓝 1))
    (hf : ∀ᶠ i in atTop, 2 ≤ N i ∧ 2 ≤ W i) :
    Tendsto (fun i => optimum (N i) (W i)) atTop (𝓝 ((1+√5)/2)) := by
  have hh := crossover zero_lt_one hx hl hf
  norm_num [curve] at hh
  exact hh

def terms (J : Type) [Fintype J] (V : Finset (Finset (Fin n))) (u k : ℕ) :=
  sInf {m : ℕ | ∃ H : Finset (Finset (Fin n ⊕ Fin n × J)),
    TwoFamilies.Agrees (TwoFamilies.code J V) H 2 ∧ H.card ≤ m ∧
    ∀ A ∈ H, A.card ≤ n+u*(k+1)+k}

theorem exact_rewrite {J : Type} [Fintype J] (hj : Fintype.card J = k+2)
    (hn : 2 ≤ n) (hu : 2 ≤ u)
    {V : Finset (Finset (Fin n))} (h : TwoFamilies.ArrayCovers V 2) :
    terms J V u k = arrayMinimum (Fin n) u := by
  have he := TwoFamilies.weighted_two_iff hj (by simpa) h hu
  rw [Fintype.card_fin] at he
  unfold terms
  simp_rw [he]
  exact csInf_Ici

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
