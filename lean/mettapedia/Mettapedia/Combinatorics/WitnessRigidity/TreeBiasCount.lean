import Mettapedia.Combinatorics.WitnessRigidity.TreeBiasIncidence

/-!
# A finite upper bound for proper three-colourings from local contraction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TreeBias
open Finset DynamicCover Profile ColourBias ColourBias.Net
open scoped Classical

variable {V : Type*} {n k : ℕ}

variable [Fintype V] {G H : Net V} {u v : V} {B : ℝ} {m : ℕ}
variable {q : V → V → ℝ} {γ : ℝ}

noncomputable def liftFactor (γ B : ℝ) (k : ℕ) := 2/3*(1+2*(γ^k * B))

theorem liftFactor_pos (h : 0 ≤ γ) (b : 0 ≤ B) (k : ℕ) : 0 < liftFactor γ B k := by
  unfold liftFactor
  positivity

theorem Contract.count_sub (cost : Contract G q γ) (g : Clear G (2*k))
    (b : 0 ≤ B) (cap : ∀ u v, u ∈ G.adj v → q u v ≤ B)
    (sub : H ≤ G) (edges : incidences H = 2*m) :
    mass (Colourings H) ≤ 3^Fintype.card V * liftFactor γ B k ^ m := by
  induction m generalizing H with
  | zero =>
    simp only [mul_zero] at edges
    simp [no_edges edges]
  | succ m ih =>
    obtain ⟨v,u,e⟩ := some_edge (H := H) (by omega)
    have h := cost.edge_bound g sub e
    have le : 2/3*(1+2*(γ^k * q u v)) ≤ liftFactor γ B k := by
      unfold liftFactor
      have l := mul_le_mul_of_nonneg_left (cap u v (sub v e)) (pow_nonneg cost.pos k)
      linarith only [l]
    have sm : remove H u v ≤ G := fun i => (remove_le H u v i).trans (sub i)
    have sz : incidences (remove H u v) = 2*m := by
      have := two_less e
      omega
    apply h.trans
    conv_rhs => rw [pow_succ,← mul_assoc,mul_comm _ (liftFactor γ B k)]
    exact mul_le_mul le (ih sm sz) (ColourBias.pos _) (liftFactor_pos cost.pos b k).le

theorem Contract.count (cost : Contract G q γ) (g : Clear G (2*k))
    (b : 0 ≤ B) (cap : ∀ u v, u ∈ G.adj v → q u v ≤ B)
    (edges : incidences G = 2*m) :
    (hits (Proper (fun v u => u ∈ G.adj v)) : ℝ) ≤
      3^Fintype.card V * liftFactor γ B k ^ m := by
  have eq : Colourings G = Proper (fun v u => u ∈ G.adj v) := by
    funext x
    simp [Colourings,Net.good,Proper]
  have h := cost.count_sub g b cap (fun _ => Subset.rfl) edges
  rw [eq] at h
  exact h

end Mettapedia.Combinatorics.WitnessRigidity.TreeBias
