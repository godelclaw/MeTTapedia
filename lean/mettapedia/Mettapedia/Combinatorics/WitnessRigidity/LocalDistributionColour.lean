import Mettapedia.Combinatorics.WitnessRigidity.LocalDistributionVariation

/-!
# Transfer to the local-distribution formulation of three-colouring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
open Finset SimpleGraph
open scoped Classical

variable {Ω V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable section

open ShortHinge

/-- A table for a class of observed metrics works on every finite graph
whose clipped distance satisfies the specified geometry. -/
def Covers (D : System Ω (Fin 3)) (k : ℕ) (V : Type*) [DecidableEq V] :=
  ∀ (d : V → V → ℕ), Geometry d → ∀ H : SimpleGraph V, (∀ x y, d x y = 1 ↔ H.Adj x y) →
    ∃ read, Reads H D k read

theorem transfer {D : System Ω (Fin 3)} {m : Ω → ℕ} {k : ℕ}
    (hc : Covers D k V) (ht : Table D m) (hg : 9 ≤ G.egirth) :
    Accepts G (Fin 3) k := by
  obtain ⟨read,hr⟩ := hc (clip G 4) (geometry hg) G (fun _ _ => one G (by decide))
  exact hr.accepts ht 0

/-- A named table obligation for the level-five range. -/
theorem through_seventeen {D : System Ω (Fin 3)} {m : Ω → ℕ}
    (hc : Covers D 5 V) (ht : Table D m) (g : ℕ)
    (h9 : 9 ≤ g) (h17 : g ≤ 17) (hg : (g : ℕ∞) ≤ G.egirth) :
    ∃ μ : Finset V → (V → Fin 3) → ℚ,
      (∀ s a, 0 ≤ μ s a) ∧
      (∀ s, s.card ≤ g / 3 → ∑ a, μ s a = 1) ∧
      (∀ s a, s.card ≤ g / 3 → 0 < μ s a → ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → a x ≠ a y) ∧
      ∀ s t, s ⊆ t → t.card ≤ g / 3 → ∀ a : V → Fin 3,
        (∑ b ∈ univ with ∀ i ∈ s, b i = a i, μ s b) =
        ∑ b ∈ univ with ∀ i ∈ s, b i = a i, μ t b := by
  have ha : 9 ≤ G.egirth := le_trans (by exact_mod_cast h9) hg
  obtain ⟨μ,h,hp⟩ := (transfer hc ht ha).down (show g / 3 ≤ 5 by omega)
  refine ⟨μ,h.nn,h.total,hp,?_⟩
  intro s t hst ht a
  have he (f : (V → Fin 3) → ℚ) :
      (∑ b ∈ univ with ∀ i ∈ s, b i = a i, f b) = marginal f s a := by
    unfold marginal
    apply sum_congr _ (fun _ _ => rfl)
    ext b
    simp only [mem_filter,mem_univ,true_and]
    rfl
  rw [he,he]
  exact h.restrict s t hst ht a

end

end Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
