import Mettapedia.Combinatorics.WitnessRigidity.HoleAttain

/-!
# A reading must admit a second point when the sole exception has the wrong parity
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Hole
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

variable {r : ℕ} {x y : Cube I}

/-- In odd length a reading through a word cannot meet the cube in that word
and at most one other word of its own parity. -/
theorem escape (small : 2*r < Fintype.card I) (L : Probe I r)
    (n : x ≠ y) (p : parity x = parity y) :
    ∃ z, z ≠ y ∧ z ≠ x ∧ L (mask (changes x z)) = 0 := by
  let v (i : Fin r) : Vec I →ₗ[F] F := (LinearMap.proj i).comp (L.comp (orient x))
  let f := fun z => if L (mask (changes x z)) = 0 then (1:F) else 0
  have g : f ∈ space sign (Bit I) (2*r) := by
    have a := sign_grid.product x v univ
    rw [card_univ,Fintype.card_fin] at a
    have e : f = fun z => ∏ i, (1 - (v i (sign z - sign x))^2) := by
      funext z
      unfold f
      rw [← orient_mask,← test_value]
      rfl
    rwa [e]
  have e := cancel small g
  by_contra! h
  rw [← sum_erase_add _ _ (mem_univ y)] at e
  have t : ∑ z ∈ univ.erase y, parity z * f z = parity x := by
    rw [sum_eq_single_of_mem x (mem_erase.mpr ⟨n,mem_univ _⟩)]
    · simp [f,← orient_mask]
    intro z a ne
    simp [f,h z (mem_erase.mp a).1 ne]
  rw [t,p] at e
  have b : f y = 0 ∨ f y = 1 := by unfold f; split <;> simp
  exact (by decide : ∀ a c : F, a ≠ 0 → c = 0 ∨ c = 1 → a+a*c ≠ 0)
    _ _ (parity_ne y) b e

theorem forced (small : 2*r < Fintype.card I) (L : Probe I r)
    (n : x ≠ y) (p : parity x = parity y) {z : Cube I}
    (iso : ∀ w, w ≠ y → w ≠ z → L (mask (changes x w)) = 0 → w = x) :
    L (mask (changes x z)) = 0 := by
  obtain ⟨w,a,b,c⟩ := escape small L n p
  have eq : w = z := by_contra (fun e => b (iso w a e c))
  exact eq ▸ c

end Mettapedia.Combinatorics.WitnessRigidity.Hole
