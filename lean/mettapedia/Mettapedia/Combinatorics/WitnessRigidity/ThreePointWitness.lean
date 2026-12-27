import Mettapedia.Combinatorics.WitnessRigidity.ThreePointSort

/-!
# The necessary three-atom control for any family of modular observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

variable [Fintype X] {p q : X → ℝ}

def Recorded (A : I → X → ℝ) (p q : X → ℝ) :=
  ∀ i, mean p (A i) = mean q (A i)

def Preserved (A : I → X → ℝ) (f : X → ℝ) :=
  ∀ ⦃p q⦄, (∀ a, 0 ≤ p a) → (∀ a, 0 ≤ q a) → Sorted q →
    Recorded A p q → mean p f ≤ 0 → mean q f ≤ 0

def three (x y z : X) (t : ℝ) := point x + point y + t • point z

omit [Lattice X] [Fintype X] in
theorem three_nn {t : ℝ} (ht : 0 ≤ t) (x y z a : X) : 0 ≤ three x y z t a := by
  have he (v : X) : 0 ≤ point v a := by unfold point;split <;> norm_num
  exact add_nonneg (add_nonneg (he _) (he _)) (mul_nonneg ht (he _))

omit [Lattice X] in
theorem mean_three (x y z : X) (t : ℝ) (f : X → ℝ) :
    mean (three x y z t) f = f x + f y + t * f z := by
  have e (p : X → ℝ) : mean p f = mean f p := sum_congr rfl fun _ _ => mul_comm ..
  rw [e,three,mean_add,mean_add,mean_scale]
  simp only [← e,at_point]

omit [Lattice X] [Fintype X] in
theorem three_support {a : X} {t : ℝ} (h : 0 < three x y z t a) :
    a = x ∨ a = y ∨ a = z := by
  by_contra! hn
  simp [three,point,hn] at h

omit [Fintype X] in
theorem Aligned.sorted (h : Aligned x y z) (t : ℝ) :
    Sorted (three (x ⊓ y) (x ⊔ y) z t) := by
  intro a ha b hb
  have he : x ⊓ y ≤ x ⊔ y := inf_le_left.trans le_sup_left
  rcases three_support ha with rfl|rfl|rfl <;> rcases three_support hb with rfl|rfl|rfl <;>
    first | exact .inl le_rfl | exact .inl he | exact .inr he | exact h.1 |
      exact h.2 | exact h.1.symm | exact h.2.symm

theorem Preserved.test {A : I → X → ℝ} (h : Preserved A f) (hm : ∀ i, Modular (A i)) :
    Test f := by
  intro x y z hz t ht he
  rw [← mean_three] at he ⊢
  exact h (three_nn ht _ _ _) (three_nn ht _ _ _) (hz.sorted t)
    (fun i => by rw [mean_three,mean_three,hm i x y]) he

/-- On a finite lattice, a sorting witness exists for every input. -/
theorem exists_sort (hp : ∀ x, 0 ≤ p x) : ∃ q, (∀ x, 0 ≤ q x) ∧ Same p q ∧ Sorted q := by
  have ht : Test (fun _ : X => 0) := by simp [Test]
  obtain ⟨q,hq,hs,_,ho⟩ := ht.sort hp (by simp [mean])
  exact ⟨q,hq,hs,ho⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
