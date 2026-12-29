import Mettapedia.Combinatorics.WitnessRigidity.PercentTail

/-!
# Density in a transcript of randomly revealed entries
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {X J V : Type*} [Fintype X] [Fintype J] [Fintype V]
variable {m : X → ℝ} {P : X → Prop} {A F E : X → Finset J} {f : ℕ}
variable {g : Finset J → X → V} {T : Finset J} {z : X}

omit [Fintype V] in
theorem draws (hm : Distribution m) (A : X → Finset J) :
    Distribution (fun u : X × Finset J => m u.1 * ticket (A u.1) u.2) where
  pos u := mul_nonneg (hm.pos _) (ticket_nonneg _ _)
  total := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) hm.total
    have hh := ticket_total (empty_subset (A x))
    simp only [empty_subset,ite_true,card_empty,pow_zero] at hh
    dsimp only
    rw [← mul_sum,hh,mul_one]

omit [Fintype V] in
theorem good_mass (hm : Distribution m)
    (hu : ∀ x, m x ≠ 0 → P x → F x ⊆ A x ∧ E x ⊆ A x ∧ Disjoint (E x) (F x) ∧ (F x).card ≤ f) :
    (99/100:ℝ)^f / 2 * bulk m P ≤
      bulk (fun u : X × Finset J => m u.1 * ticket (A u.1) u.2)
        (fun u => P u.1 ∧ adequate (F u.1) (E u.1) u.2) := by
  rw [bulk,bulk,Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases hx : m x = 0
  · simp [hx,keep]
  by_cases hp : P x
  · obtain ⟨ha,he,hd,hf⟩ := hu x hx hp
    simp only [keep,hp,true_and,ite_true]
    simp_rw [← mul_ite_zero]
    rw [← mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 99/100)
        (by norm_num) hf) (by norm_num : (0:ℝ) ≤ 2)).trans (many_adequate ha he hd)) (hm.pos x)
  · simp [keep,hp]

def message (m : X → ℝ) (A : X → Finset J) (g : Finset J → X → V)
    (T : Finset J) (z x : X) :=
  if g T x = g T z then m x * ticket (A x) T else 0

def posterior (m : X → ℝ) (A : X → Finset J) (g : Finset J → X → V)
    (T : Finset J) (z x : X) := message m A g T z x / ∑ y, message m A g T z y

omit [Fintype J] [Fintype V] in
theorem posterior_support {x : X} (hx : posterior m A g T z x ≠ 0) :
    m x ≠ 0 ∧ T ⊆ A x ∧ g T x = g T z := by
  have hh : message m A g T z x ≠ 0 := by
    intro he
    simp [posterior,he] at hx
  by_cases he : g T x = g T z
  · simp only [message,he,ite_true] at hh
    refine ⟨left_ne_zero_of_mul hh,?_,he⟩
    by_contra hn
    simp [ticket,hn] at hh
  · simp [message,he] at hh

omit [Fintype V] in
theorem message_mass (m : X → ℝ) (A : X → Finset J) (g : Finset J → X → V)
    (T : Finset J) (z : X) (Q : X × Finset J → Prop) :
    bulk (fun u : X × Finset J => m u.1 * ticket (A u.1) u.2)
      (fun u => Q u ∧ (u.2,g u.2 u.1) = (T,g T z)) =
    bulk (message m A g T z) (fun x => Q (x,T)) := by
  rw [bulk,bulk,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single T]
  · by_cases hg : g T x = g T z <;> simp [keep,message,hg]
  · intro j _ hj
    simp [keep,hj]
  · simp

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
