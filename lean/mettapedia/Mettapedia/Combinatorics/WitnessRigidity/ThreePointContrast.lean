import Mettapedia.Combinatorics.WitnessRigidity.ThreePointExact

/-!
# An exact observer distinguishes any two atoms even up to positive scaling
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

variable [Fintype X] {p q : X → ℝ}
variable {A : I → X → ℝ}

def Reads (A : I → X → ℝ) (g : X → ℝ) :=
  ∀ ⦃p q⦄, (∀ a, 0 ≤ p a) → (∀ a, 0 ≤ q a) →
    Recorded A p q → mean p g = mean q g

omit [Lattice X] in
theorem read_row (A : I → X → ℝ) (i : I) : Reads A (A i) :=
  fun _ _ _ _ he => he i

omit [Lattice X] in
theorem Reads.mix {g : X → ℝ} (hf : Reads A f) (hg : Reads A g) (c d : ℝ) :
    Reads A (c • f + d • g) := by
  intro p q hp hq he
  rw [mean_add,mean_scale,mean_scale,hf hp hq he,hg hp hq he,mean_add,mean_scale,mean_scale]

theorem Reads.test (hf : Reads A f) (h : Exact A) : Test f := by
  apply (h _).mp
  intro p q hp hq _ he hh
  rwa [← hf hp hq he]

theorem Exact.contrast (h : Exact A) (hn : x ≠ y) :
    ∃ g, Reads A g ∧ 0 < g x ∧ g y < 0 := by
  obtain ⟨i,hi⟩ : ∃ i, A i x ≠ 0 := by
    by_contra! he
    exact h.apart hn.symm le_rfl (fun i => (he i).trans (zero_mul _).symm)
  let a := (A i x)⁻¹
  let g := a • A i + (0 : ℝ) • A i
  have hg := (read_row A i).mix (read_row A i) a 0
  have hx : g x = 1 := by simp [g,a,hi]
  rcases lt_or_ge (g y) 0 with hy|hy
  · exact ⟨g,hg,hx.symm ▸ zero_lt_one,hy⟩
  obtain ⟨j,hj⟩ : ∃ j, A j y ≠ g y * A j x := by
    by_contra! he
    exact h.apart hn hy he
  let b := (1 : ℝ) • A j + (-A j x) • g
  have hb : Reads A b := (read_row A j).mix hg _ _
  have hx' : b x = 0 := by simp [b,hx]
  have hy' : b y ≠ 0 := by
    simp only [b,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
    exact fun e => hj (by linarith)
  let c := (-1-g y)/b y
  refine ⟨_,hg.mix hb 1 c,?_,?_⟩
  · change 0 < (1:ℝ) * g x + c * b x
    simp [hx,hx']
  · change (1:ℝ) * g y + c * b y < 0
    rw [show c * b y = -1-g y from div_mul_cancel₀ _ hy']
    linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
