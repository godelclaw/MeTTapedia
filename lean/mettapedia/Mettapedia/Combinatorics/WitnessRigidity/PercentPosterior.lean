import Mettapedia.Combinatorics.WitnessRigidity.PercentMessage

/-!
# Averaging before the favorable event is disclosed
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {X J V : Type*} [Fintype X] [Fintype J] [Fintype V]
variable {m : X → ℝ} {P : X → Prop} {A F E : X → Finset J} {f : ℕ}
variable {g : Finset J → X → V} {T : Finset J} {z : X}

omit [Fintype V] [Fintype J] in
theorem posterior_law (hm : Distribution m) (hz : 0 < ∑ y, message m A g T z y) :
    Distribution (posterior m A g T z) where
  pos x := by
    unfold posterior
    apply div_nonneg _ hz.le
    unfold message
    split
    · exact mul_nonneg (hm.pos _) (ticket_nonneg _ _)
    · exact le_rfl
  total := by
    simp only [posterior,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hz.ne'

omit [Fintype V] [Fintype J] in
theorem posterior_bulk (m : X → ℝ) (A : X → Finset J) (g : Finset J → X → V)
    (T : Finset J) (z : X) (P : X → Prop) :
    bulk (posterior m A g T z) P =
      bulk (message m A g T z) P / ∑ y, message m A g T z y := by
  simp only [bulk,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp [keep,h,posterior,div_eq_mul_inv]

/-- Only the chosen entries and their reported values are conditioned on.
The success criterion is an event under this posterior. -/
theorem reveal (hm : Distribution m) (hb : 0 < bulk m P)
    (hu : ∀ x, m x ≠ 0 → P x → F x ⊆ A x ∧ E x ⊆ A x ∧ Disjoint (E x) (F x) ∧ (F x).card ≤ f)
    (g : Finset J → X → V) :
    ∃ T z, m z ≠ 0 ∧ P z ∧ T ⊆ A z ∧ adequate (F z) (E z) T ∧
      Distribution (posterior m A g T z) ∧
      (99/100:ℝ)^f / 2 * bulk m P ≤
        bulk (posterior m A g T z) (fun x => P x ∧ adequate (F x) (E x) T) := by
  let Q (u : X × Finset J) := P u.1 ∧ adequate (F u.1) (E u.1) u.2
  let M (u : X × Finset J) := m u.1 * ticket (A u.1) u.2
  have hp : Distribution M := draws hm A
  have hq : 0 < bulk M Q := lt_of_lt_of_le (by positivity) (good_mass hm hu)
  obtain ⟨⟨z,T⟩,hz,hz',hc⟩ := avg_fiber (g := fun u => (u.2,g u.2 u.1)) hp.pos hq
  have ht : T ⊆ A z := by
    by_contra hn
    simp [M,ticket,hn] at hz
  have hv : 0 < ∑ x, message m A g T z x := by
    have hh := hp.pos (z,T)
    apply sum_pos' _ ⟨z,mem_univ _,?_⟩
    · intro x _
      unfold message
      split
      · exact hp.pos (x,T)
      · exact le_rfl
    · simpa only [message,ite_true,M] using hh.lt_of_ne (Ne.symm hz)
  refine ⟨T,z,left_ne_zero_of_mul hz,hz'.1,ht,hz'.2,posterior_law hm hv,?_⟩
  have he : bulk M (fun u => (u.2,g u.2 u.1) = (T,g T z)) = ∑ x, message m A g T z x := by
    have ht' := message_mass m A g T z (fun _ => True)
    simp only [true_and] at ht'
    exact ht'.trans (by simp [bulk,keep])
  dsimp only at hc
  rw [hp.total,one_mul,he] at hc
  have hh : bulk M Q * (∑ x, message m A g T z x) ≤
      bulk (message m A g T z) (fun x => Q (x,T)) := hc.trans_eq (message_mass m A g T z Q)
  rw [posterior_bulk,le_div_iff₀ hv]
  exact (mul_le_mul_of_nonneg_right (good_mass hm hu) hv.le).trans hh

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
