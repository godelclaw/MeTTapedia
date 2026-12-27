import Mettapedia.Combinatorics.WitnessRigidity.ThreePointProduct

/-!
# Characterizing all two-atom tests at arbitrary weights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

variable [Fintype X] {p q : X → ℝ}
variable {A : I → X → ℝ}

def Two (f : X → ℝ) :=
  ∀ x y, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a * f x + b * (f x + f y) ≤ 0 → a * f x + b * (f (x ⊓ y) + f (x ⊔ y)) ≤ 0

def OnTwo (A : I → X → ℝ) (f : X → ℝ) :=
  ∀ x y, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ ⦃q⦄, (∀ z, 0 ≤ q z) → Sorted q →
    Recorded A (a • point x + b • point y) q →
    mean (a • point x + b • point y) f ≤ 0 → mean q f ≤ 0

def weighted (a b : ℝ) (x y z : X) := a • point z + b • (point x + point y)

omit [Lattice X] in
theorem mean_weighted (a b : ℝ) (x y z : X) (f : X → ℝ) :
    mean (weighted a b x y z) f = a * f z + b * (f x + f y) := by
  have e (p : X → ℝ) : mean p f = mean f p := sum_congr rfl fun _ _ => mul_comm ..
  rw [e,weighted,mean_add,mean_scale,mean_scale,mean_add]
  simp only [← e,at_point]

omit [Lattice X] [Fintype X] in
theorem weighted_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y z t : X) :
    0 ≤ weighted a b x y z t := by
  have hp (x : X) : 0 ≤ point x t := by unfold point;split <;> norm_num
  exact add_nonneg (mul_nonneg ha (hp _)) (mul_nonneg hb (add_nonneg (hp _) (hp _)))

omit [Fintype X] in
theorem weighted_sorted (a b : ℝ) (x y : X) :
    Sorted (weighted a b (x ⊓ y) (x ⊔ y) x) := by
  have h (t) (ht : 0 < weighted a b (x ⊓ y) (x ⊔ y) x t) :
      0 < three (x ⊓ y) (x ⊔ y) x 1 t := by
    have hh : t = x ⊓ y ∨ t = x ⊔ y ∨ t = x := by
      by_contra! hn
      simp [weighted,point,hn] at ht
    rcases hh with rfl|rfl|rfl <;> simp [three,point] <;> split_ifs <;> norm_num
  exact fun u hu v hv => (first x y).sorted 1 u (h _ hu) v (h _ hv)

theorem two_iff (hm : ∀ i, Modular (A i)) (hu : Determines A) :
    OnTwo A f ↔ Two f := by
  have ha (a b : ℝ) (x y : X) :
      (a+b) • point x + b • point y = weighted a b x y x := by
    rw [weighted,add_smul,smul_add,add_assoc]
  have he (a b : ℝ) (x y : X) :
      Recorded A (weighted a b x y x) (weighted a b (x ⊓ y) (x ⊔ y) x) := by
    intro i
    rw [mean_weighted,mean_weighted,hm i x y]
  constructor
  · intro h x y a b h₁ h₂
    have hh := h x y (a+b) b (add_nonneg h₁ h₂) h₂
      (weighted_nn h₁ h₂ (x ⊓ y) (x ⊔ y) x) (weighted_sorted a b x y)
    rw [ha] at hh
    simpa only [mean_weighted] using hh (he a b x y)
  intro h x y a b h₁ h₂ q hq ho
  have hh (x y : X) (a b : ℝ) (h₁ : 0 ≤ a) (h₂ : 0 ≤ b) :
      Recorded A (weighted a b x y x) q → mean (weighted a b x y x) f ≤ 0 → mean q f ≤ 0 := by
    intro hw
    have eq := hu hq (weighted_nn h₁ h₂ _ _ _) ho (weighted_sorted a b x y)
      (fun i => (hw i).symm.trans (he a b x y i))
    rw [eq,mean_weighted,mean_weighted]
    exact h x y a b h₁ h₂
  rcases le_total b a with h'|h'
  · simpa only [← ha,sub_add_cancel] using hh x y (a-b) b (sub_nonneg.mpr h') h₂
  · rw [add_comm]
    simpa only [← ha,sub_add_cancel] using hh y x (b-a) a (sub_nonneg.mpr h') h₁

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
