import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthShape

/-!
# Dualization and binary depth
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
theorem dual_either (f g : Game) : (either f g).dual = both f.dual g.dual := by
  unfold both either
  rw [dual]
  congr 1
  funext b
  cases b <;> rfl

theorem dual_both (f g : Game) : (both f g).dual = either f.dual g.dual := by
  unfold both either
  rw [dual]
  congr 1
  funext b
  cases b <;> rfl

theorem Fits.transport (h : Fits d f) (h₁ : g ≤ f) (h₂ : f ≤ g) : Fits d g := by
  obtain ⟨t,ht,hu⟩ := h
  exact ⟨t,h₁.trans ht,hu.trans h₂⟩

theorem flipped (t : Shape d) : Fits d (interpret t).dual := by
  induction d with
  | zero => exact fits_done t 0
  | succ d ih =>
    change Bool × Shape d × Shape d at t
    rcases t with ⟨(_|_),x,y⟩
    · change Fits _ (both (interpret x) (interpret y)).dual
      rw [dual_both]
      exact bits_either (ih x) (ih y)
    change Fits _ (either (interpret x) (interpret y)).dual
    rw [dual_either]
    exact bits_both (ih x) (ih y)

theorem Fits.swap (h : Fits d f) : Fits d f.dual := by
  obtain ⟨t,ht,hu⟩ := h
  exact (flipped t).transport (dual_le.mpr hu) (dual_le.mpr ht)

theorem binary_seed (i : Letter 3) : Fits 13 (seed.play i) := by
  have hh (n : ℕ) (x : Fin 3) : Fits (2*n) (level n x) := by
    induction n generalizing x with
    | zero => exact fits_done _ _
    | succ n ih =>
      rw [Nat.mul_succ]
      exact bits_either (fits_done _ _) (bits_both (ih _) (ih _))
  change Fits 13 (piece (label i))
  exact bits_both ((hh _ _).raise (by omega)) ((hh _ _).raise (by omega))

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
