import MettapediaFourColor.LocalPortPrismProduct

/-!
# Nesting intervals multiplies the ordered laws

A return at j encloses a shorter interval. Its exponent agrees with
the common label at i and j, so the two ends and all of the interior
compose to a single step on the original row.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {s : ℕ → Bool} {v u : ℕ → ℤ} {l i j n : ℕ}

inductive Nest (s : ℕ → Bool) (x : ℕ → Ink) : ℕ → ℕ → Prop
  | empty (i : ℕ) : Nest s x i i
  | flat {i n : ℕ} (lt : i < n) (eq : row (x i) = row (x (i+1)))
      (more : Nest s x (i+1) n) : Nest s x i n
  | returnPair {i j n : ℕ} (ij : i < j) (jn : j < n) (label : s i = s j)
      (eq : row (x i) = row (x (j+1))) (inner : row (x (i+1)) = row (x j))
      (bill : score s (col ∘ x) (i+1) j = rise (s i) (col (x (i+1))) (col (x j)))
      (middle : Nest s x (i+1) j) (more : Nest s x (j+1) n) : Nest s x i n

variable {G : Type*} [Group G] {x : ℕ → Ink}

theorem Nest.product (F : Ink → G) (net : Nest s x i n) :
    word F s x i n = gen F (row (x i)) ^ score s (col ∘ x) i n := by
  induction net with
  | empty i => simp [word,score]
  | @flat i n lt eq _ ih =>
    rw [word.cut _ _ _ (Nat.le_succ i) lt,score.cut _ _ (Nat.le_succ i) lt,
      word.one,score.one,ih,on_row F (s i) eq,zpow_add,eq]
    rfl
  | @returnPair i j n ij jn label eq inner bill _ _ mid more =>
    have w : word F s x i (j+1) = piece F (s i) (x i) (x (j+1)) := by
      rw [word.cut _ _ _ ij.le (Nat.le_succ j),word.one,
        word.cut _ _ _ (Nat.le_succ i) ij,word.one,mid,bill,← on_row F (s i) inner,
        ← label,piece.chain,piece.chain]
    have h : score s (col ∘ x) i (j+1) = rise (s i) (col (x i)) (col (x (j+1))) := by
      rw [score.cut _ _ ij.le (Nat.le_succ j),score.one,
        score.cut _ _ (Nat.le_succ i) ij,score.one,bill,← label]
      simp only [Function.comp_apply,rise.chain]
    rw [word.cut _ _ _ (by omega : i ≤ j+1) jn,score.cut _ _ (by omega : i ≤ j+1) jn,
      w,h,on_row F (s i) eq,more,zpow_add,eq]

end
end FourColor.Augment.Local.Port.Dual.Prism
