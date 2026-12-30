import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderComplete

/-!
# Controlling all nonzero entry signs by placing the origin of the potential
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

variable {G : Paths} {u w V Z : ℕ} {v q : G.Values H}

structure Ready (R : X → X → Prop) (c p : X → X → ℝ) (H L : ℕ) (t δ : ℝ)
    (f : X → ℝ) : Prop extends Instance R c p H L t δ f where
  edge : Exact R c p t δ f
  high : 1 ≤ 2*t-δ
  low : t+δ ≤ 1

structure Near (R : X → X → Prop) (c : X → X → ℝ) (H : ℕ) : Prop where
  nonzero : ∀ i j, R i j → i ≠ j → 1 ≤ |c i j|
  exceptional : ∃ a b, ∀ i j, R i j → i ≠ j → |c i j| = H ∨ (i = a ∧ j = b)

def Same (R : X → X → Prop) (c p : X → X → ℝ) :=
  ∀ i j, R i j → i ≠ j → 0 < c i j * p i j

theorem Near.reverse (h : Near R c H) : Near R (reverse c) H := by
  obtain ⟨i,j,hg⟩ := h.exceptional
  exact ⟨fun a b ha hb => by simpa [Completion.reverse] using h.nonzero a b ha hb,
    i,j,fun a b ha hb => by simpa [Completion.reverse] using hg a b ha hb⟩

theorem Ready.move (h : Ready R c p H L t δ f) (r : ℝ) :
    Ready R c p H L t δ (fun i => f i - r) := by
  have he : Exact R c p t δ (fun i => f i - r) := by
    intro i j hg hn
    rw [h.edge i j hg hn]
    unfold adjust
    ring
  exact ⟨{ h.toInstance with band := he.band h.source h.target h.step.le },he,h.high,h.low⟩

theorem Ready.price (h : Ready R c p H L t δ f) {i j : X} (hg : R i j) (hn : i ≠ j) :
    shift p f i j = t*c i j + δ + (part f j - part f i) := by
  rw [shift,h.edge i j hg hn]
  unfold adjust part
  ring

theorem Ready.large (h : Ready R c p H L t δ f) {i j : X} (hg : R i j) (hn : i ≠ j)
    (ha : 2 ≤ |c i j|) : 0 < c i j * shift p f i j := by
  rw [h.price hg hn]
  rcases le_abs.mp ha with hh|hh
  · apply mul_pos (by linarith)
    linarith [mul_le_mul_of_nonneg_left hh h.multiplier,spread f i j,h.step,h.high]
  apply mul_pos_of_neg_of_neg (by linarith)
  linarith [mul_le_mul_of_nonneg_left hh h.multiplier,spread f j i,h.high]

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
