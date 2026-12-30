import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderRate
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderIndependent

/-!
# Concatenating single classes and the two asymptotic rates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


theorem Stable.nonneg {S : Finset (Fin n → X)} (h : Stable R c S) (hc : Normal c)
    {x y} (hx : x ∈ S) (hy : y ∈ S) (hr : Power (Fin n) R x y) : 0 ≤ bill c x y := by
  by_cases hn : x = y
  · rw [hn,hc.diagonal]
  exact (h.strict hx hy hr hn).le

theorem Stable.append {S : Finset (Fin n → X)} {T : Finset (Fin m → X)}
    (hs : Stable R c S) (ht : Stable R c T) (hc : Normal c) :
    Stable R c ((S ×ˢ T).image (fun z => Fin.append z.1 z.2)) := by
  rintro _ hx _ hy
  obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨p,q⟩,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨hu,hv⟩ := mem_product.mp hp
  obtain ⟨hp,hq⟩ := mem_product.mp hq
  rintro ⟨hr,he⟩
  have ha : Power (Fin n) R u p := by
    intro i
    simpa using hr (Fin.castAdd m i)
  have hb : Power (Fin m) R v q := by
    intro i
    simpa using hr (Fin.natAdd n i)
  have hc' : bill c u p + bill c v q ≤ 0 := by
    rw [bill,Fin.sum_univ_add] at he
    simpa [bill] using he
  have hz := hs.nonneg hc hu hp ha
  have hw := ht.nonneg hc hv hq hb
  obtain rfl := hs _ hu _ hp ⟨ha,by linarith⟩
  obtain rfl := ht _ hv _ hq ⟨hb,by linarith⟩
  rfl

variable [Fintype X]

theorem supermul (R : X → X → Prop) (hc : Normal c) (n m : ℕ) :
    alpha R c n * alpha R c m ≤ alpha R c (n+m) := by
  obtain ⟨S,hs,es⟩ := maximal R c n
  obtain ⟨T,ht,et⟩ := maximal R c m
  have hi : Function.Injective (fun z : (Fin n → X) × (Fin m → X) => Fin.append z.1 z.2) := by
    intro u v he
    apply Prod.ext
    · funext i
      simpa using congrFun he (Fin.castAdd m i)
    funext j
    simpa using congrFun he (Fin.natAdd n j)
  have hl := (hs.append ht hc).le
  rwa [card_image_of_injective _ hi,card_product,es,et] at hl

theorem alpha_le (R : X → X → Prop) (c : X → X → ℝ) (n : ℕ) :
    alpha R c n ≤ Fintype.card X ^ n := by
  obtain ⟨S,_,es⟩ := maximal R c n
  simpa [es] using card_le_univ S

theorem capacity [Nonempty X] (R : X → X → Prop) (hc : Normal c) :
    ∃ b, Envelope (alpha R c) b :=
  growth (alpha_pos R c) (supermul R hc) (alpha_le R c)

theorem product_rate {r s : ℝ} (hr : Rate (cost R c) r) (hs : Envelope (alpha R c) s) :
    (Fintype.card X : ℝ) ≤ r * s := by
  refine ge_of_tendsto (hr.2.2.mul hs.2.2) ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hl : (Fintype.card X : ℝ)^i ≤ (cost R c i : ℝ) * alpha R c i := by
    exact_mod_cast product_bound R c i
  have he := Real.rpow_le_rpow (by positivity) hl (show 0 ≤ (i : ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) hi.ne',
    Real.mul_rpow (by positivity) (by positivity)] at he
  exact he
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
