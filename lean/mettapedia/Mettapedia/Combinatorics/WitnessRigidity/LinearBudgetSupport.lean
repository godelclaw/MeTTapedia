import Mettapedia.Combinatorics.WitnessRigidity.LinearBudgetTransfer

/-!
# Predicate preservation when the output lies on a fixed support
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
open Finset JointTest
open scoped Classical

variable {I X : Type*} [Fintype X]

noncomputable section

/-- The output may be required to lie on a particular set. -/
def Preserves (A : I → X → ℝ) (T : X → Prop) (f : X → ℝ) :=
  ∀ p q : X → ℝ, (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) → (∀ x, 0 < q x → T x) →
    (∀ i, mean p (A i) = mean q (A i)) → mean p f ≤ 0 → mean q f ≤ 0

def extend (T : X → Prop) (q : Subtype T → ℝ) (x : X) :=
  if h : T x then q ⟨x,h⟩ else 0

theorem extended (T : X → Prop) (q : Subtype T → ℝ) (f : X → ℝ) :
    mean (extend T q) f = mean q (fun x => f x.val) := by
  let g (x) := extend T q x * f x
  have he : ∑ x : {x // ¬T x}, g x.val = 0 := by
    exact sum_eq_zero fun x _ => by simp [g,extend,x.property]
  have hs := Fintype.sum_subtype_add_sum_subtype T g
  rw [he,add_zero] at hs
  change (∑ x, g x) = _
  rw [← hs]
  exact sum_congr rfl fun x _ => by simp [g,extend,x.property]

variable [Fintype I] {A : I → X → ℝ} {T : X → Prop} {f : X → ℝ}

theorem preserves_iff :
    Preserves A T f ↔ ∃ (l : ℝ) (u : I → ℝ), 0 ≤ l ∧
      (∀ x, charge univ u A x ≤ l * f x) ∧ ∀ x, T x → f x ≤ charge univ u A x := by
  constructor
  · intro h
    have hh : Transfers A (fun i (x : Subtype T) => A i x.val) f (fun x => f x.val) := by
      intro p q hp hq he hh
      rw [← extended]
      apply h p _ hp _ _ _ hh
      · intro x
        unfold extend
        split
        · exact hq _
        · exact le_rfl
      · intro x hx
        by_contra hn
        simp [extend,hn] at hx
      · intro i
        rw [extended]
        exact he i
    obtain ⟨l,u,hl,hu,hv⟩ := hh.certificate
    exact ⟨l,u,hl,hu,fun x hx => hv ⟨x,hx⟩⟩
  rintro ⟨l,u,hl,hu,hv⟩ p q hp hq ht he hh
  have hh₀ : mean p (charge univ u A) ≤ mean p (l • f) := mean_mono hp hu
  have hh₁ : mean q f ≤ mean q (charge univ u A) := by
    apply sum_le_sum
    intro x _
    rcases (hq x).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (hv x (ht x h)) h.le
  rw [mean_charge,mean_scale] at hh₀
  rw [mean_charge] at hh₁
  simp_rw [he] at hh₀
  exact hh₁.trans (hh₀.trans (mul_nonpos_of_nonneg_of_nonpos hl hh))

end

end Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
