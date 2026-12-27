import Mettapedia.Combinatorics.WitnessRigidity.PriceResolutionSharp

/-!
# The distinction between adjusting a row and changing an individual entry
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
open Finset Priced SpokeFit TropicalMenu PatternRate
open scoped Classical

variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {δ : ℝ} {n m k : ℕ}
variable [Fintype W] {r : ℕ}

open PriceRegister

open Filter

theorem bounded (W : Type*) {u : ∀ i : ℕ, (Fin i → W) → ℝ}
    (h : ∀ i, ∃ l : ℝ, ∀ w, l ≤ u i w ∧ u i w ≤ l+1) : Intervals u 1 := by
  refine ⟨fun _ => 1,?_,Eventually.of_forall ?_⟩
  · have eq : root (fun _ => 1) = fun _ => 1 := by ext; simp [root]
    rw [eq]
    exact tendsto_const_nhds
  intro i
  obtain ⟨l,e⟩ := h i
  exact ⟨fun _ => 0,fun _ => l,e⟩

noncomputable def noise (δ : ℝ) (u v : W) : ℝ := if u = v then 0 else δ

theorem perturb (W : Type*) [Fintype W] [Nonempty W] (n : ℕ) {δ : ℝ} (pos : 0 < δ) :
    let R := repeatTest (PriceRegister.full (W := W)) n
    width R (fun _ _ => (0 : ℝ)) univ = 1 ∧
    width R (noise δ) univ = Fintype.card W ^ n ∧
    (∀ a b : Fin n → W, 0 ≤ noise δ a b ∧ noise δ a b ≤ δ) := by
  intro T
  have eq : T = (fun _ _ => True) := by ext; simp [T,repeatTest,PriceRegister.full]
  rw [eq]
  refine ⟨le_antisymm (all_ones_ordered (fun _ => (0 : ℝ))) ?_,?_,?_⟩
  · let w : Fin n → W := fun _ => Classical.arbitrary W
    exact (constant_iff _).mpr ⟨fun _ => w,fun _ => w,fun _ _ _ => Subsingleton.elim _ _,
      fun _ => mem_univ _,fun _ => trivial,fun _ _ _ _ => Subsingleton.elim _ _⟩
  · have h : Private (fun (_ _ : Fin n → W) => True) (noise δ) univ := by
      intro w _
      refine ⟨w,trivial,fun v _ _ le => ?_⟩
      by_contra ne
      simp [noise,ne,pos.not_ge] at le
    simpa [Fintype.card_fun] using Priced.maximal_iff.mpr h
  intro a b
  unfold noise
  split <;> simp [pos.le]

end Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
