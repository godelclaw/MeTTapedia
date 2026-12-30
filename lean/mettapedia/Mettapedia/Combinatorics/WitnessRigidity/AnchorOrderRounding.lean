import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderBoundedReal

/-!
# Integral changes of potential and a bound on the new edge prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Completion

variable {H L : ℕ} {t δ : ℝ} {f : X → ℝ}

def whole (f : X → ℝ) (i : X) : ℝ := ⌊f i⌋
def part (f : X → ℝ) (i : X) := f i - whole f i
def shift (p : X → X → ℝ) (f : X → ℝ) (i j : X) := p i j - (whole f j - whole f i)

theorem spread (f : X → ℝ) (i j : X) : part f i - part f j < 1 := by
  unfold part whole
  linarith [Int.floor_le (f j),Int.lt_floor_add_one (f i)]

theorem change (hc : Normal p) (f : X → ℝ) : Normal (shift p f) := by
  intro i
  simp [shift,hc i]

theorem charge [Fintype X] (f : X → ℝ) {x y : Fin n → X} (h : Balanced univ x y) :
    bill (shift p f) x y = bill p x y := by
  simp only [bill,shift,sum_sub_distrib,h.sum (whole f),sub_self,sub_zero]

theorem lattice {s : ℝ} (hz : ∃ z : ℤ, s = z) (hu : s < (H:ℝ) + 1)
    (hl : -(H:ℝ) - 1 < s) : |s| ≤ H := by
  obtain ⟨z,rfl⟩ := hz
  have hh : z < (H:ℤ)+1 := by exact_mod_cast hu
  have ht : -(H:ℤ)-1 < z := by exact_mod_cast hl
  exact_mod_cast (show |z| ≤ (H:ℤ) by rw [abs_le]; omega)

def Band (R : X → X → Prop) (c p : X → X → ℝ) (t δ : ℝ) (f : X → ℝ) :=
  ∀ i j, R i j → adjust c t f i j ≤ p i j ∧ p i j ≤ adjust c t f i j + δ

theorem rounded (h : Band R c p t δ f) (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (hh : t*H + δ ≤ H) (hc : integral R c H) (hp : ∀ i j, R i j → ∃ z : ℤ, p i j = z) :
    integral R (shift p f) H := by
  intro i j hg
  have hz : ∃ z : ℤ, shift p f i j = z := by
    obtain ⟨z,he⟩ := hp i j hg
    exact ⟨z - (⌊f j⌋ - ⌊f i⌋),by simp [shift,whole,he]⟩
  refine ⟨hz,lattice hz ?_ ?_⟩
  · have hu := (h i j hg).2
    have hs := spread f j i
    unfold adjust at hu
    unfold part at hs
    unfold shift
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hc i j hg).2).2 ht]
  have hl := (h i j hg).1
  have hs := spread f i j
  unfold adjust at hl
  unfold part at hs
  unfold shift
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hc i j hg).2).1 ht]

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
