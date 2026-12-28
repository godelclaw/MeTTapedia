import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityConnectivity

/-!
# Sharing the weight of an internal edge among its endpoints
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
open Finset DecisionObserver
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype E] [Fintype A] [Nonempty A]

noncomputable section

def share (r : E → A → I) (w : E → ℝ) (s : Finset I) (e : E) (i : I) :=
  if ∀ a, r e a ∈ s then
    ∑ a, if r e a = i then w e / Fintype.card A else 0
  else 0

variable {r : E → A → I} {w : E → ℝ} {p ε : I → ℝ} {s : Finset I}
variable {e : E} {t : Finset I}

omit [Fintype I] [Fintype E] [Nonempty A] in
theorem share_nn (r : E → A → I) (hw : ∀ e, 0 ≤ w e) (s : Finset I) (e : E) (i : I) :
    0 ≤ share r w s e i := by
  have := hw e
  unfold share
  split
  · apply sum_nonneg
    intro a _
    split <;> positivity
  exact le_rfl

omit [Fintype I] [Fintype E] [Nonempty A] in
theorem share_pos (he : 0 < w e) (hs : ∀ a, r e a ∈ s) (a : A) :
    0 < share r w s e (r e a) := by
  let : Nonempty A := ⟨a⟩
  have hc : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [share,hs,forall_const,ite_true]
  apply lt_of_lt_of_le _ (single_le_sum _ (mem_univ a))
  · simp
    positivity
  intro b _
  split <;> positivity

omit [Fintype I] [Fintype E] in
theorem share_full (hs : ∀ a, r e a ∈ s) (ht : ∀ a, r e a ∈ t) (w : E → ℝ) :
    ∑ i ∈ t, share r w s e i = w e := by
  simp only [share,hs,forall_const,ite_true]
  rw [sum_comm]
  simp [ht]
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [Fintype I] [Fintype E] in
theorem share_total (r : E → A → I) (w : E → ℝ) (s : Finset I) (e : E) :
    ∑ i ∈ s, share r w s e i = if ∀ a, r e a ∈ s then w e else 0 := by
  split
  next h => exact share_full h h w
  next h => simp [share,h]

omit [Fintype I] [Fintype E] in
theorem share_bound (r : E → A → I) (hw : ∀ e, 0 ≤ w e) (h : t ⊆ s) (e : E) :
    (if ∀ a, r e a ∈ t then w e else 0) ≤ ∑ i ∈ t, share r w s e i := by
  split
  next ht => exact (share_full (fun a => h (ht a)) ht w).symm.le
  exact sum_nonneg fun i _ => share_nn _ hw _ _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
