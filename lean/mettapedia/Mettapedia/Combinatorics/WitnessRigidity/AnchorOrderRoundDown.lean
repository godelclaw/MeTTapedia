import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSubsetSums

/-!
# Rounding missing entries against the fractional part of a potential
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

namespace Concordance

variable {u : ℤ}

def close (R : X → X → Prop) (c p : X → X → ℝ) (u : ℤ)
    (t δ : ℝ) (f : X → ℝ) (i j : X) :=
  if R i j then shift p f i j else (⌊adjust (fill R c u) t (part f) i j + δ⌋:ℝ)

variable (h : Ready R c p H L t δ f)
include h

theorem interval (i j : X) (hne : i ≠ j) :
    let a := adjust (fill R c u) t (part f) i j + δ
    let d := close R c p u t δ f i j
    a - (if R i j then 0 else 1) ≤ d ∧ d ≤ a := by
  by_cases hg : R i j
  · simp only [close,hg,ite_true,adjust,fill,h.price hg hne,sub_zero]
    constructor <;> linarith
  simp only [close,hg,ite_false]
  exact ⟨by linarith [Int.lt_floor_add_one (adjust (fill R c u) t (part f) i j + δ)],
    Int.floor_le _⟩

theorem below (u : ℤ) (i j : X) : close R c p u t δ f i j ≤
    adjust (fill R c u) t (part f) i j + δ := by
  by_cases he : i = j
  · subst j
    simp [close,fill,h.refl i,change h.target f i,adjust,h.source i,h.step.le]
  exact (interval h i j he).2

theorem signs (hs : Same R c (shift p f)) (hu : u = 4 ∨ u = -2) :
    Same (allEdges X) (fill R c u) (close R c p u t δ f) := by
  intro i j _ hn
  by_cases hg : R i j
  · simpa only [close,hg,ite_true,fill] using hs i j hg hn
  have hh := interval (u := u) h i j hn
  simp only [fill,adjust,hg,ite_false] at hh ⊢
  rcases hu with rfl|rfl
  · push_cast at hh ⊢
    apply mul_pos (by norm_num)
    linarith [h.high,h.step,spread f i j]
  push_cast at hh ⊢
  apply mul_pos_of_neg_of_neg (by norm_num)
  linarith [h.high,spread f j i]

theorem limit (hH : 6 ≤ H) (hu : u = 4 ∨ u = -2) :
    integral (allEdges X) (close R c p u t δ f) H := by
  intro i j _
  by_cases hg : R i j
  · simpa only [close,hg,ite_true] using
      rounded h.band h.multiplier h.step.le h.height h.input h.integer i j hg
  have hh := interval (u := u) h i j (fun he => hg (he ▸ h.refl i))
  have hz : ∃ k : ℤ, close R c p u t δ f i j = k := by
    simp only [close,hg,ite_false]
    exact ⟨_,rfl⟩
  have he : 6 ≤ (H:ℝ) := by exact_mod_cast hH
  simp only [fill,adjust,hg,ite_false] at hh
  refine ⟨hz,lattice hz ?_ ?_⟩ <;> rcases hu with rfl|rfl <;> push_cast at hh <;>
    linarith [spread f i j,spread f j i,h.multiplier,h.step,h.low]

end Concordance

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
