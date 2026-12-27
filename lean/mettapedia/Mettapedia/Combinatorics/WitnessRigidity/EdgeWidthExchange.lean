import Mettapedia.Combinatorics.WitnessRigidity.EdgeWidthTradeoff
import Mettapedia.Combinatorics.WitnessRigidity.PermutationCutsMinor

/-!
# Residual tests for every tensor with precisely permutation support
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
open Matrix Finset Module
open scoped Classical

variable {K D X Y U V : Type*} [Field K] [Fintype D] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {b : ℕ}

noncomputable section

open CutChain PermutationCuts

variable {I : Type*} [Fintype I] [DecidableEq I] {F : (I → I) → K} {s : Finset I} {i : I}

abbrev Choices (s : Finset I) := ↥(powersetCard s.card (univ : Finset I))

def sample (F : (I → I) → K) (s : Finset I) (i : I) (p : Choices s → Equiv.Perm I)
    (d : Choices s) (x : I) (y : I → I) : K :=
  F (joinAt s (p d) (Function.update y i x))

omit [Fintype I] in
theorem collision (h : i ∉ s) (p q : Equiv.Perm I)
    {j k : I} (a : j ∉ s) (c : k ∉ s) (d : j ≠ k) :
    ¬ Function.Injective (joinAt s q (Function.update (p ∘ Equiv.swap i k) i (p j))) := by
  let z := Equiv.swap i k j
  have b : z ≠ i := by
    intro e
    have u : Equiv.swap i k j = Equiv.swap i k k := by simpa [z] using e
    exact d ((Equiv.swap i k).injective u)
  have f : z ∉ s := by
    by_cases w : j = i
    · simp [w,z,c]
    simp [z,Equiv.swap_apply_of_ne_of_ne w d,a]
  intro inj
  apply b
  apply inj
  have t : Equiv.swap i k z = j := by simp [z]
  simp [joinAt,b,h,t,f]

theorem samples {p : Choices s → Equiv.Perm I} (d : ∀ u, s.image (p u) = u.val)
    (h : Supported F) (hi : i ∉ s) : Tests (sample F s i p) (Fintype.card I - s.card) := by
  let o := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe (sᶜ : Finset I)).trans (card_compl s))).symm
  let t (j : Fin (Fintype.card I - s.card)) := (o j).val
  have inj : Function.Injective t := Subtype.val_injective.comp o.injective
  have a (j) : t j ∉ s := mem_compl.mp (o j).property
  intro u
  refine ⟨fun j => p u (t j),fun j => p u ∘ Equiv.swap i (t j),?_⟩
  intro v j k
  rw [sample,h]
  by_cases b : j = k
  · subst k
    let r := p u * Equiv.swap i (t j)
    have e : Function.update (p u ∘ Equiv.swap i (t j)) i (p u (t j)) = (r : I → I) := by
      ext z
      by_cases w : z = i <;> simp [r,w]
    rw [e]
    have g : s.image r = u.val := by
      rw [← d u]
      exact image_congr fun z hz => by
        simp [r,Equiv.swap_apply_of_ne_of_ne (show z ≠ i by grind) (show z ≠ t j by grind)]
    constructor
    · intro v1
      have m := agree v1.1
      rw [d,g] at m
      exact ⟨Subtype.ext m,rfl⟩
    rintro ⟨rfl,_⟩
    have eq : joinAt s (p v) r = (r : I → I) := by
      ext z
      by_cases hz : z ∈ s
      · simp [joinAt,r,hz,Equiv.swap_apply_of_ne_of_ne (show z ≠ i by grind)
          (show z ≠ t j by grind)]
      simp [joinAt,hz]
    rw [eq]
    exact r.bijective
  exact iff_of_false (fun g => collision hi (p u) (p v) (a j) (a k) (fun w => b (inj w)) g.1)
    (fun g => b g.2)

end

end Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
