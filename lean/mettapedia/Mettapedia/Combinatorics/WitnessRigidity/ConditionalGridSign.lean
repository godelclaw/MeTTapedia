import Mettapedia.Combinatorics.WitnessRigidity.ThreePointPair

/-!
# Which comparisons can change threshold preservation?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
open Finset JointTest ThreePoint
open scoped Classical

variable {X : Type*} [Lattice X]
variable {f g : X → ℝ} {x y : X}

noncomputable section

def Signs (f g : X → ℝ) :=
  ∀ x, (0 ≤ f x ↔ 0 ≤ g x) ∧ (f x ≤ 0 ↔ g x ≤ 0)

def Moves (f g : X → ℝ) :=
  ∀ x y, Rises g x y → Rises f x y

omit [Lattice X] in
theorem Signs.symm (h : Signs f g) : Signs g f :=
  fun x => ⟨(h x).1.symm,(h x).2.symm⟩

theorem propagate (hs : Signs f g) (h : Test f) (hr : Rises f x y) :
    Above g x y ∨ Below g x y := by
  rcases h.sign hr with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hh (z) (hz : Aligned x y z) := (hs z).1.mp (hb z hz)
    left
    refine ⟨?_,hh⟩
    by_contra! hn
    have hx := (hs x).2.mpr (by linarith [hh y (second x y)])
    have hy := (hs y).2.mpr (by linarith [hh x (first x y)])
    linarith
  · have hh (z) (hz : Aligned x y z) := (hs z).2.mp (hb z hz)
    right
    refine ⟨?_,hh⟩
    by_contra! hn
    have hx := (hs x).1.mpr (by linarith [hh y (second x y)])
    have hy := (hs y).1.mpr (by linarith [hh x (first x y)])
    linarith

theorem transfer (hs : Signs f g) (hr : Moves f g) (h : Test f) : Test g :=
  finite_test.mpr fun x y he => propagate hs h (hr x y he)

theorem interpolate {e c : X → ℝ} {a b d : ℝ} (ha : a ≤ b) (hd : b ≤ d)
    (hs : Signs (e - a • c) (e - b • c)) (ht : Signs (e - d • c) (e - b • c))
    (h₁ : Test (e - a • c)) (h₂ : Test (e - d • c)) : Test (e - b • c) := by
  apply finite_test.mpr
  intro x y he
  have hh : Rises (e - a • c) x y ∨ Rises (e - d • c) x y := by
    by_contra! hn
    simp only [Rises,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hn he
    rcases le_total (c x + c y) (c (x ⊓ y) + c (x ⊔ y)) with h|h
    · linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]
    · linarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr h)]
  rcases hh with hh|hh
  · exact propagate hs h₁ hh
  · exact propagate ht h₂ hh

end

end Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
