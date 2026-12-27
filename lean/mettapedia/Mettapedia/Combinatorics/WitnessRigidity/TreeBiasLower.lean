import Mettapedia.Combinatorics.WitnessRigidity.TreeBiasCount

/-!
# Lower bound from the reverse colour comparison
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TreeBias
open Finset DynamicCover Profile ColourBias ColourBias.Net
open scoped Classical

variable {V : Type*} {n k : ℕ}

variable [Fintype V] {G H : Net V} {u v : V} {B : ℝ} {m : ℕ}
variable {q : V → V → ℝ} {γ : ℝ}

theorem lower {P : Family V} {e : ℝ} (h : Bias e (avoid P v)) (he : 0 ≤ e) (i : Colour) :
    (2/3*(1-2*e)) * mass P ≤ avoid P v i := by
  have side (j : Colour) : avoid P v j - avoid P v i ≤ e * (mass P + mass P) :=
    (h j i).trans (mul_le_mul_of_nonneg_left
      (add_le_add (avoid_le P v j) (avoid_le P v i)) he)
  have both := sum_le_sum (s := univ.erase i) (fun j _ => side j)
  rw [sum_sub_distrib,sum_const,sum_const,card_erase_of_mem (mem_univ i)] at both
  norm_num at both
  rw [avoid_sum] at both
  linarith only [both]

noncomputable def lowerFactor (γ B : ℝ) (k : ℕ) := 2/3*(1-2*(γ^k * B))

theorem Contract.edge_lower (cost : Contract G q γ) (g : Clear G (2*k))
    (cap : ∀ u v, u ∈ G.adj v → q u v ≤ B) (sub : H ≤ G) (e : u ∈ H.adj v) :
    lowerFactor γ B k * mass (Colourings (remove H u v)) ≤ mass (Colourings H) := by
  rw [← partition (Colourings H) u,← partition (Colourings (remove H u v)) u,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← fixed_mass (remove H u v),edge_pin e]
  have c := cut sub g e i
  have pos := pow_nonneg cost.pos k
  apply le_trans _ (lower (cost.decay g c) (mul_nonneg pos (cost.nonneg c.edge)) i)
  apply mul_le_mul_of_nonneg_right _ (ColourBias.pos _)
  unfold lowerFactor
  linarith only [mul_le_mul_of_nonneg_left (cap u v c.edge) pos]

theorem Contract.count_lower (cost : Contract G q γ) (g : Clear G (2*k))
    (b : 0 ≤ lowerFactor γ B k) (cap : ∀ u v, u ∈ G.adj v → q u v ≤ B)
    (sub : H ≤ G) (edges : incidences H = 2*m) :
    3^Fintype.card V * lowerFactor γ B k ^ m ≤ mass (Colourings H) := by
  induction m generalizing H with
  | zero =>
    simp only [mul_zero] at edges
    simp [no_edges edges]
  | succ m ih =>
    obtain ⟨v,u,e⟩ := some_edge (H := H) (by omega)
    have sm : remove H u v ≤ G := fun i => (remove_le H u v i).trans (sub i)
    have sz : incidences (remove H u v) = 2*m := by
      have := two_less e
      omega
    rw [pow_succ,← mul_assoc,mul_comm _ (lowerFactor γ B k)]
    exact (mul_le_mul_of_nonneg_left (ih sm sz) b).trans (cost.edge_lower g cap sub e)

end Mettapedia.Combinatorics.WitnessRigidity.TreeBias
