import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleGain

/-!
# From strict margins to finite capped arrays throughout an intensity interval
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


theorem enough (ha : Available p l b r) (hp : 0 < p) (hX : 0 < X)
    (hb : 0 < b) (he : 0 < ε) (hz : b+(r:ℝ)*(1+ε) < X)
    (hδ : 0 < δ) (hg : β < gain p l r X ε) :
    ∀ᶠ x in atTop, ∀ n u : ℕ, 2 ≤ n → 2 ≤ u → ratio n u = x →
      δ ≤ intensity n u → intensity n u ≤ β →
      arrayMinimum (Fin n) u ≤ total p l b X x := by
  obtain ⟨G,J,hG,hJ,hg',hj,⟨H⟩⟩ := ha
  obtain ⟨η,_,_,hpals⟩ := large_palettes hb he
  have hr := eventual_room b hp (by positivity) hz hδ
  have hgain := (gain_rate b r l ε hp hX).eventually (lt_mem_nhds hg)
  have hc := (side_large b (show 0 < X/p by positivity)).eventually hpals
  filter_upwards [eventually_gt_atTop (p:ℝ),eventually_gt_atTop 1,hr,hgain,hc]
    with x hx hx' hR hGa hd n u hn hu hq hlo hhi
  subst x
  let s := side b (X/p) (ratio n u)
  have hs : Good s b := good b (X/p) (ratio n u)
  obtain ⟨hm,hk⟩ := hd hs
  have Hroom := hR n u (by omega) (by omega) rfl hlo
  have Hcap := sufficient (NeZero.pos s) hm Hroom
  have Hcard := sufficient_count hn hp hx' (hhi.trans_lt hGa) hk
  have hf := finite_array H hn (by rw [hg']; exact group_ge hp n)
    (group_large hp (by omega) hx) (chunks_large hp hx) (slots hp hu) hs
    (group_ge (NeZero.pos s) _) Hcap Hcard
  rw [hg',hj] at hf
  exact hf

theorem neighborhood (ha : 0 < α) (hc : curve α < C) :
    ∃ β B : ℝ, α < β ∧ ∀ n u : ℕ, 2 ≤ n → 2 ≤ u → B < ratio n u →
      α/2 ≤ intensity n u → intensity n u ≤ β → optimum n u < C := by
  obtain ⟨b,r,X,ε,hb,_,he,_,hz,h,hy⟩ := margins ha hc
  have hX : 0 < X := lt_of_le_of_lt (by positivity) hz
  have hc' := lt_trans (zero_lt_one.trans_le (curve_ge _)) hc
  obtain ⟨p,l,hp,hH,hc'',hg⟩ := replication hb hc' h hy
  obtain ⟨β,hβ,hβ'⟩ := exists_between hg
  have hh := enough hH hp hX (by omega) he hz (half_pos ha) hβ'
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hh.and (affordable b hp hX hc''))
  refine ⟨β,B,hβ,fun n u hn hu hx hlo hhi => ?_⟩
  obtain ⟨hd,hcst⟩ := hB _ hx.le
  exact (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (hd n u hn hu rfl hlo hhi)) (sq_nonneg _)).trans_lt hcst

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
