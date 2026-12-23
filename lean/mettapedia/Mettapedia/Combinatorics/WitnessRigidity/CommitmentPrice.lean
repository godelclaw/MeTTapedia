import Mettapedia.Combinatorics.WitnessRigidity.CommitmentPoint
import Mettapedia.Combinatorics.WitnessRigidity.CommitmentShare

/-!
# The common plan costs one for every population pair
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {p : X → ℝ} {q : Y → ℝ} {f : I → X ⊕ Y → X ⊕ Y}
omit [Fintype X] [Fintype Y] in
theorem total_one (h : Separate f) (x : X) (y : Y) : price (share f) x y = 1 := by
  obtain ⟨i,hi⟩ := h x y
  have hn : 0 < count f x y := by
    have hh := share_count f i x y
    simp [tariffs,miss,hi] at hh
    exact one_pos.trans_le hh
  simp only [price,total,one_mul,share,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ hn.ne'

theorem cost_one (hp : Law p) (hq : Law q) (h : Separate f) :
    value p q (price (share f)) = 1 := by
  obtain ⟨π,hπ,he⟩ := attained hp hq (price (share f))
  rw [← he,cost]
  have hc : Function.uncurry (price (share f)) = fun _ => 1 :=
    funext fun z => total_one h z.1 z.2
  rw [hc,mean_const (hπ.law hp)]

theorem share_nn (hp : Law p) (hq : Law q) (f : I → X ⊕ Y → X ⊕ Y) (i : I) :
    0 ≤ value p q (share f i) :=
  value_nn hp hq fun x y => (share_unit f i x y).1

theorem share_lower (hp : Law p) (hq : Law q) (f : I → X ⊕ Y → X ⊕ Y) (i : I) :
    value p q (tariffs f i) ≤ Fintype.card I * value p q (share f i) := by
  rw [← value_scale hp hq (Nat.cast_nonneg _)]
  exact value_mono hp hq (priced f i)

theorem share_upper (hp : Law p) (hq : Law q) (f : I → X ⊕ Y → X ⊕ Y) (i : I) :
    value p q (share f i) ≤ value p q (tariffs f i) := by
  apply value_mono hp hq
  intro x y
  by_cases h : f i (.inl x) = f i (.inr y)
  · simp [share,tariffs,miss,h]
  exact (share_unit f i x y).2.trans_eq (by simp [tariffs,miss,h])

theorem price_gap (hp : Law p) (hq : Law q) (h : Separate f) :
    saving (share f) p q = 1 - ∑ i, value p q (share f i) := by
  rw [← saving_gain,gain,cost_one hp hq h]

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
