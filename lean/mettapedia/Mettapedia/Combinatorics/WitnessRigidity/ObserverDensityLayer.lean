import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityModel

/-!
# A layer of an arbitrary nonnegative price vector
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
open Finset DecisionObserver
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype E] [Fintype A] [Nonempty A]

noncomputable section

variable {r : E → A → I} {w : E → ℝ} {p ε : I → ℝ} {s : Finset I}

def rest (s : Finset I) (p : I → ℝ) (u : ℝ) (i : I) := if i ∈ s then p i - u else 0

variable {u : ℝ}

omit [Fintype I] in
theorem rest_nonneg (hu : ∀ i ∈ s, u ≤ p i) (i : I) : 0 ≤ rest s p u i := by
  unfold rest
  split
  next h => exact sub_nonneg.mpr (hu i h)
  exact le_rfl

omit [Fintype I] [Fintype E] in
theorem low_zero (r : E → A → I) (e : E) (hp : ∀ i, 0 ≤ p i)
    (hz : ∃ a, p (r e a) = 0) : low r e p = 0 := by
  obtain ⟨a,ha⟩ := hz
  obtain ⟨b,hb⟩ := attained_low r e p
  exact le_antisymm ((low_le r e p a).trans_eq ha) (hb.symm ▸ hp _)

omit [Fintype I] [Fintype E] in
theorem low_layer (r : E → A → I) (e : E) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ i ∈ s, u ≤ p i) :
    low r e (cut s p) = low r e (rest s p u) + if ∀ a, r e a ∈ s then u else 0 := by
  split
  next h =>
    obtain ⟨a,ha⟩ := attained_low r e (cut s p)
    obtain ⟨b,hb⟩ := attained_low r e (rest s p u)
    have h₁ := low_le r e (cut s p) b
    have h₂ := low_le r e (rest s p u) a
    rw [ha] at h₁
    rw [hb] at h₂
    rw [ha,hb]
    simp only [cut,rest,h,ite_true] at h₁ h₂ ⊢
    linarith
  next h =>
    push Not at h
    obtain ⟨a,ha⟩ := h
    rw [low_zero r e (fun i => show 0 ≤ cut s p i by unfold cut; split <;> simp [hp])
        ⟨a,by simp [cut,ha]⟩,low_zero r e (rest_nonneg hu) ⟨a,by simp [rest,ha]⟩,add_zero]

omit [Fintype I] in
theorem damage_layer (r : E → A → I) (w : E → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ i ∈ s, u ≤ p i) :
    damage r w (cut s p) = damage r w (rest s p u) + u * inside r w s := by
  rw [damage,damage,inside,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [low_layer r e hp hu,mul_add]
  split <;> ring

end

end Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
