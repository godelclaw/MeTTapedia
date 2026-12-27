import Mettapedia.Combinatorics.WitnessRigidity.BranchCountParameters
import Mettapedia.Combinatorics.WitnessRigidity.ProfileBlocks

/-!
# From two local estimates to a uniform lower bound over all fields
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BranchCount
open Finset DynamicCover Profile ColourBias TreeBias
open scoped Classical

universe u

variable {m n d e h k : ℕ} {a B γ C r q : ℝ}

structure Block (d e h n : ℕ) (a B γ C : ℝ) where
  V : Type
  fv : Fintype V
  ne : Nonempty V
  G : Net V
  p : V → V → ℝ
  w : V → V → ℝ
  size : Fintype.card V = d*h
  links : incidences G = 2*(e*h)
  clear : Clear G n
  growth : Growth G p a B
  cost : Contract G w γ
  cap : ∀ i j, i ∈ G.adj j → w i j ≤ C

attribute [instance] Block.fv Block.ne

def Supply (d e : ℕ) (a B γ C : ℝ) :=
  ∀ n : ℕ, ∃ l : ℕ, 0 < l ∧ ∀ t : ℕ, 0 < t →
    Nonempty (Block d e (t*l) n a B γ C)

namespace Block

variable (T : Block d e h n a B γ C)

def graph (i j : ℕ) : Graph :=
  corona (edge T.G) (symmetric T.G) T.G.out i j

theorem sizes (i j : ℕ) :
    Fintype.card (T.graph i j).A = d*h+i ∧
    Fintype.card (T.graph i j).B = d*h+j := by
  change Fintype.card (T.V ⊕ Fin i) = _ ∧ Fintype.card (T.V ⊕ Fin j) = _
  simp [Fintype.card_sum,T.size]

theorem finite_bound (depth : m ≤ n) (depth' : 2*k ≤ n)
    (pos : 0 < r) (test : Feasible a B r m) (cq : 0 ≤ C) (hq : 0 ≤ q)
    (balance : 3^d * liftFactor γ C k ^ e * q ≤ (3*r)^d) (i j : ℕ) :
    Enough.{u} (T.graph i j) (q^h) := by
  let G := T.graph i j
  have high : (3*r)^(d*h) ≤ G.count := by
    have low := T.growth.abundance (T.clear.shorter depth) pos test
    rw [T.size] at low
    apply low.trans
    have hi : hits (Full (edge T.G)) ≤ G.count :=
      corona_count (edge T.G) (symmetric T.G) T.G.out i j
    exact_mod_cast hi
  intro K _
  have small : (G.cost K : ℝ) ≤ (3^d * liftFactor γ C k ^ e)^h := by
    have card := T.cost.count (T.clear.shorter depth') cq T.cap T.links
    have hi : G.cost K ≤ hits (Proper (edge T.G)) :=
      corona_cost (edge T.G) (symmetric T.G) T.G.out i j K
    have le : (G.cost K : ℝ) ≤ hits (Proper (edge T.G)) := by exact_mod_cast hi
    apply (le.trans card).trans_eq
    rw [T.size,mul_pow,← pow_mul,← pow_mul]
  have count : 0 < G.count := by
    exact_mod_cast (show (0:ℝ) < G.count from (by positivity : 0 < (3*r)^(d*h)).trans_le high)
  refine ⟨G.positive K count, ?_⟩
  apply (mul_le_mul_of_nonneg_right small (pow_nonneg hq h)).trans
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by have := liftFactor_pos T.cost.pos cq k; positivity) balance h).trans
  rwa [← pow_mul]

end Block

end Mettapedia.Combinatorics.WitnessRigidity.BranchCount
