import Mettapedia.Combinatorics.WitnessRigidity.ThreePointMedian

/-!
# Which families of measurements make the three-point test exact?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

variable [Fintype X] {p q : X → ℝ}
variable {A : I → X → ℝ}

def Exact (A : I → X → ℝ) :=
  ∀ f, Preserved A f ↔ Test f

def MeasuresMass (A : I → X → ℝ) :=
  ∀ ⦃p q⦄, (∀ a, 0 ≤ p a) → (∀ a, 0 ≤ q a) →
    Recorded A p q → mean p 1 = mean q 1

omit [Fintype X] in
theorem Modular.test (h : Modular f) : Test f := by
  intro x y _ _ _ _ hh
  rwa [← h x y]

omit [Fintype X] in
theorem Modular.center (h : Modular f) (c d : ℝ) :
    Modular (fun x => c * f x + d) := by
  intro x y
  linear_combination c * h x y

omit [Lattice X] in
theorem mean_center (p f : X → ℝ) (c d : ℝ) :
    mean p (fun x => c * f x + d) = c * mean p f + d * mean p 1 := by
  have hh : (fun x => c * f x + d) = c • f + d • (1 : X → ℝ) := by
    funext x
    simp
  rw [hh,mean_add,mean_scale,mean_scale]

theorem Exact.apart (h : Exact A) (hn : x ≠ y) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ i, A i y = c * A i x) : False := by
  let d := bit fun a => a ≠ x
  have ht : Test d := by
    intro a b z _ t hn he
    have hh (i : X) : 0 ≤ d i := by unfold d bit;split <;> norm_num
    have hw := mul_nonneg hn (hh z)
    have h₀ : a = x := by
      by_contra hx
      have ha : d a = 1 := by simp [d,bit,hx]
      linarith [hh b]
    have h₁ : b = x := by
      by_contra hy
      have ha : d b = 1 := by simp [d,bit,hy]
      linarith [hh a]
    subst a b
    simpa using he
  have hp (i x : X) : 0 ≤ point i x := by unfold point;split <;> norm_num
  have hs : Sorted (point y) := by
    intro a ha b hb
    by_cases h₀ : a = y
    · by_cases h₁ : b = y
      · simp [h₀,h₁]
      simp [point,h₁] at hb
    simp [point,h₀] at ha
  have ee (g : X → ℝ) : mean (c • point x) g = c * g x := by
    rw [← at_point x g]
    simp [mean,mul_sum,mul_assoc]
  have hw : Recorded A (c • point x) (point y) := by
    intro i
    rw [ee,at_point,he]
  have hh := (h _).mpr ht (p := c • point x) (fun i => mul_nonneg hc (hp x i)) (hp y) hs hw
    (by simp [ee,d,bit])
  norm_num [at_point,d,bit,Ne.symm hn] at hh

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
