import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportEndpoint
import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportFixed

/-!
# Normalized families of flows with a common signed boundary
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
variable {E Z I : Type*} [Fintype E] [Fintype Z] [Fintype I]
variable {a b : E → Z} {L : Z → Prop} {u : I × E → ℝ} {w : Z → ℝ}
def slice (u : I × E → ℝ) (i : I) := fun e => u (i,e)

structure Across (a b : E → Z) (L : Z → Prop) : Prop where
  src : ∀ e, L (a e)
  dst : ∀ e, ¬ L (b e)

structure Family (a b : E → Z) (L : Z → Prop) (u : I × E → ℝ) (w : Z → ℝ) : Prop where
  nn : ∀ z, 0 ≤ u z
  total : onLeft L w = 1
  flow : ∀ i, net a b (slice u i) = w

theorem onLeft_add (L : Z → Prop) (w v : Z → ℝ) :
    onLeft L (w + v) = onLeft L w + onLeft L v := by
  rw [onLeft,onLeft,onLeft,← sum_add_distrib]
  exact sum_congr rfl fun z _ => by by_cases h : L z <;> simp [h]

theorem onLeft_scale (L : Z → Prop) (w : Z → ℝ) (r : ℝ) :
    onLeft L (r • w) = r * onLeft L w := by
  simp [onLeft,mul_sum,mul_ite]

theorem Across.total (h : Across a b L) (x : E → ℝ) :
    onLeft L (net a b x) = ∑ e, x e := by
  have as_sum (v : E → Z → ℝ) :
      onLeft L (∑ e, v e) = ∑ e, onLeft L (v e) := by
    simp only [onLeft,Finset.sum_apply]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by by_cases h : L z <;> simp [h]
  rw [net,as_sum]
  refine sum_congr rfl fun e _ => ?_
  have hu (z : Z) : onLeft L (unitAt z) = if L z then 1 else 0 := by
    rw [onLeft,sum_eq_single z]
    · simp [unitAt]
    · intro t _ ht
      simp [unitAt,Ne.symm ht]
    · simp
  rw [onLeft_scale,sub_eq_add_neg,← neg_one_smul ℝ (unitAt (b e)),onLeft_add,
    onLeft_scale,hu,hu,ite_eq_left (h.src e),ite_eq_right (h.dst e)]
  simp

omit [Fintype I] in
theorem Family.shift (hu : Family a b L u w)
    {d : I × E → ℝ} {v : Z → ℝ} (hv : onLeft L v = 0)
    (hd : ∀ i, net a b (slice d i) = v)
    (r : ℝ) (hn : ∀ z, 0 ≤ (u + r • d) z) :
    Family a b L (u + r • d) (w + r • v) := by
  refine ⟨hn,by rw [onLeft_add,onLeft_scale,hv,mul_zero,add_zero,hu.total],?_⟩
  intro i
  change net a b (slice u i + r • slice d i) = _
  rw [net_add,net_scale,hd,hu.flow]

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
