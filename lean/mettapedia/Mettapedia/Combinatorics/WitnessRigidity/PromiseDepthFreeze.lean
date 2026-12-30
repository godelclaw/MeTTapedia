import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthPrice

/-!
# A single partial assignment controls both pin counts and the total price
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {α β p a c r δ : ℝ} {ν : Option Bool → ℝ}

variable [Fintype W]

def bill (a c : ℝ) (T : W → Pins I) (s : Pins I) :=
  ∑ y, price a c s (T y)

omit [DecidableEq I] in
theorem bill_nonneg (ha : 1 ≤ a) (hc : 1 ≤ c) (T : W → Pins I) (s : Pins I) :
    0 ≤ bill a c T s := sum_nonneg fun _ _ => price_nonneg ha hc _ _

theorem Tariff.total (h : Tariff α β a c) (T : W → Pins I) :
    mean (random I (pins α β)) (bill a c T) ≤ Fintype.card W := by
  unfold bill
  rw [mean_sum]
  exact (sum_le_sum (fun y _ => h.estimate (T y))).trans_eq (by simp)

structure Frozen (T : W → Pins I) (α β a c δ : ℝ) (s : Pins I) : Prop where
  budget : bill a c T s ≤ 2*Fintype.card W
  zeros : |(PromiseDepth.zeros s : ℝ) - Fintype.card I * α| ≤ δ * Fintype.card I
  ones : |(PromiseDepth.ones s : ℝ) - Fintype.card I * β| ≤ δ * Fintype.card I

theorem separate_prices {n m u v t b : ℝ} (hm : 0 < m) (hb : 0 ≤ b)
    (ht : 0 < t) (h : 4*n ≤ t^2)
    (he : t^2*b + 2*m*(u^2+v^2) ≤ t^2*m + 2*m*(n+n)) :
    b ≤ 2*m ∧ |u| ≤ t ∧ |v| ≤ t := by
  have hh : t^2*b + 2*m*(u^2+v^2) ≤ t^2*(2*m) := by
    linarith only [he,mul_le_mul_of_nonneg_right h hm.le]
  have hw : u^2+v^2 ≤ t^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*m)
    linarith only [hh,mul_nonneg (sq_nonneg t) hb]
  refine ⟨le_of_mul_le_mul_left ?_ (by positivity : 0 < t^2),?_,?_⟩
  · linarith only [hh,mul_nonneg hm.le (add_nonneg (sq_nonneg u) (sq_nonneg v))]
  · rw [← sq_le_sq₀ (abs_nonneg _) ht.le,sq_abs]
    linarith only [hw,sq_nonneg v]
  · rw [← sq_le_sq₀ (abs_nonneg _) ht.le,sq_abs]
    linarith only [hw,sq_nonneg u]

theorem Tariff.freeze [Nonempty W] [Nonempty I] (h : Tariff α β a c)
    (hδ : 0 < δ) (hn : 4 ≤ δ^2*Fintype.card I) (T : W → Pins I) :
    ∃ s, Frozen T α β a c δ s := by
  let m := (Fintype.card W : ℝ)
  let n := (Fintype.card I : ℝ)
  let u (s : Pins I) := (zeros s : ℝ)-n*α
  let v (s : Pins I) := (ones s : ℝ)-n*β
  let t := δ*n
  let score (s : Pins I) := t^2 * bill a c T s + 2*m * (u s ^ 2 + v s ^ 2)
  have hp := pins_law h.left h.right h.sum
  have hz : mean (random I (pins α β)) score ≤ t^2*m + 2*m*(n+n) := by
    unfold score
    rw [mean_add,mean_smul,mean_smul,mean_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.total T) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (add_le_add (dispersion hp (some false))
        (dispersion hp (some true))) (by unfold m; positivity))
  obtain ⟨s,_,hs⟩ := mean_exists h.law score
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  have hi : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have he : 4*n ≤ t^2 := by
    unfold t
    rw [mul_pow,sq n,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn hi.le
  obtain ⟨hb,hu,hv⟩ := separate_prices hm (bill_nonneg h.pos h.cost T s)
    (mul_pos hδ hi) he (hs.trans hz)
  exact ⟨s,hb,hu,hv⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
