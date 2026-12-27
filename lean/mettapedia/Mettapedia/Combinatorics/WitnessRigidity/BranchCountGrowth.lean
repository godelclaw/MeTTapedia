import Mettapedia.Combinatorics.WitnessRigidity.BranchCountPaths
import Mettapedia.Combinatorics.WitnessRigidity.TreeBiasCost

/-!
# A weighted nonbacktracking bound for walks starting at any given site
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BranchCount
open Finset DynamicCover Profile ColourBias TreeBias
open scoped Classical

variable {V : Type*} {m n : ℕ}

structure Growth (G : Net V) (p : V → V → ℝ) (a B : ℝ) : Prop where
  pos : 0 ≤ a
  base : 1 ≤ B
  min : ∀ u v, u ∈ G.adj v → 1 ≤ p u v
  start : ∀ v, ∑ w ∈ G.adj v, p v w ≤ a * B
  step : ∀ u v, u ∈ G.adj v → fee G p u v ≤ a * p u v

variable {G : Net V} {u v w : V} {m : ℕ} {p : V → V → ℝ} {a B : ℝ}
variable [Fintype V]

theorem merge {I X Y : Type*} [DecidableEq X] {s : Finset I} {t : Finset X}
    {f : I → Finset Y} {g : I → Y → X} {b : I → ℝ}
    (cover : t ⊆ s.biUnion fun i => (f i).image (g i))
    (le : ∀ i ∈ s, ((f i).card : ℝ) ≤ b i) :
    (t.card : ℝ) ≤ ∑ i ∈ s, b i := by
  have count : t.card ≤ ∑ i ∈ s, (f i).card :=
    (card_le_card cover).trans ((card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le))
  exact le_trans (by exact_mod_cast count : (t.card : ℝ) ≤ ∑ i ∈ s, ((f i).card : ℝ))
    (sum_le_sum le)

theorem zero (G : Net V) (l : List V) : ((tails G l 0).card : ℝ) ≤ 1 := by
  have le : tails G l 0 ⊆ {[]} := fun t h => mem_singleton.mpr
    (List.length_eq_zero_iff.mp (mem_tails.mp h).1)
  exact_mod_cast (card_le_card le).trans_eq (card_singleton _)

theorem Growth.forward (h : Growth G p a B) (e : u ∈ G.adj v) (m : ℕ) :
    ((tails G [u,v] m).card : ℝ) ≤ a^m * p u v := by
  induction m generalizing u v with
  | zero =>
    rw [pow_zero,one_mul]
    exact (zero G _).trans (h.min _ _ e)
  | succ m ih =>
    have le := merge (t := tails G [u,v] (m+1)) (s := children G u v) (f := fun w => tails G [v,w] m)
      (g := List.cons) (b := fun w => a^m * p v w) (turn (G := G) (u := u) (v := v) (m := m))
      (fun _ hw => ih (G.rev (mem_erase.mp hw).2))
    rw [← mul_sum] at le
    rw [pow_succ,mul_assoc]
    exact le.trans (mul_le_mul_of_nonneg_left (h.step _ _ e) (pow_nonneg h.pos m))

theorem Growth.ray (h : Growth G p a B) (v : V) (m : ℕ) :
    ((tails G [v] m).card : ℝ) ≤ a^m * B := by
  cases m with
  | zero =>
    rw [pow_zero,one_mul]
    exact (zero G _).trans h.base
  | succ m =>
    have le := merge (t := tails G [v] (m+1)) (s := G.adj v) (f := fun w => tails G [v,w] m)
      (g := List.cons) (b := fun w => a^m * p v w) (first (G := G) (v := v) (m := m))
      (fun _ hw => h.forward (G.rev hw) m)
    rw [← mul_sum] at le
    rw [pow_succ,mul_assoc]
    exact le.trans (mul_le_mul_of_nonneg_left (h.start v) (pow_nonneg h.pos m))

end Mettapedia.Combinatorics.WitnessRigidity.BranchCount
