import Mettapedia.Combinatorics.WitnessRigidity.NearlyFullCeiling

/-!
# Controlling both the row count and rank with no unmatched vertices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
open Finset DynamicCover Profile Sum ColourBias TreeBias BranchCount Filter
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
variable {m n d e h k : ℕ} {a B γ C r q : ℝ}

universe u

structure Instance where
  U : Type
  fv : Fintype U
  ne : Nonempty U
  edge : U → U → Prop
  sym : Std.Symm edge
  irr : ∀ i, ¬edge i i

attribute [instance] Instance.fv Instance.ne

def Instance.graph (I : Instance) := corona I.edge I.sym I.irr 0 0
def Instance.size (I : Instance) := Fintype.card I.U

variable (T : Block d e h n a B γ C) (i : ℕ)

def enlarge : Instance where
  U := (T.graph 0 i).B
  fv := inferInstance
  ne := ⟨inl (Classical.arbitrary T.V)⟩
  edge := (T.graph 0 i).right
  sym := (T.graph 0 i).sr
  irr := (T.graph 0 i).ir

theorem dimension : (enlarge T i).size = d*h+i := (T.sizes 0 i).2

theorem low (depth : m ≤ n) (pos : 0 < r) (test : Feasible a B r m) :
    (3*r)^(d*h) * 3^i ≤ ((enlarge T i).graph.count : ℝ) := by
  have b := T.growth.abundance (T.clear.shorter depth) pos test
  rw [T.size] at b
  apply (mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ 3^i by positivity)).trans
  have le : hits (Full (edge T.G)) * 3^i ≤ (enlarge T i).graph.count := by
    rw [← full_count i (symmetric T.G) T.G.out]
    exact corona_count (enlarge T i).edge (enlarge T i).sym (enlarge T i).irr 0 0
  exact_mod_cast le

theorem high (depth : 2*k ≤ n) (cq : 0 ≤ C) (K : Type*) [Field K] :
    ((enlarge T i).graph.cost K : ℝ) ≤ (3^d * liftFactor γ C k ^ e)^h * 3^i := by
  have le : (enlarge T i).graph.cost K ≤ hits (Proper (edge T.G)) * 3^i := by
    rw [← proper_count i (symmetric T.G) T.G.out]
    exact corona_cost (enlarge T i).edge (enlarge T i).sym (enlarge T i).irr 0 0 K
  have card := T.cost.count (T.clear.shorter depth) cq T.cap T.links
  have real : ((enlarge T i).graph.cost K : ℝ) ≤ (hits (Proper (edge T.G)) : ℝ) * 3^i := by
    exact_mod_cast le
  apply real.trans
  rw [T.size] at card
  rw [mul_pow,← pow_mul,← pow_mul]
  exact mul_le_mul_of_nonneg_right card (by positivity)

end Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
