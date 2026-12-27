import Mettapedia.Combinatorics.WitnessRigidity.InvariantMaskMarker

/-!
# Every coefficient of the row-product expansion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

def value (f : I → I) :=
  ∑ p ∈ families I, weight p * ∏ i, mask p i (f i)

theorem at_one (f : I → I) : value f = marked f (fun _ => (1:ℤ)) := by
  rw [value,marked,observe,sum_filter]
  apply sum_congr rfl
  intro p _
  rw [entry]
  by_cases a : passes p f <;> simp [a]

theorem vanish {f : I → I} (a : ¬ Function.Bijective f) : value f = 0 := by
  have g : ¬ Function.Surjective f :=
    fun h => a ⟨Finite.injective_iff_surjective.mpr h,h⟩
  obtain ⟨i,u⟩ := not_forall.mp g
  rw [at_one]
  exact eliminate (fun x e => u ⟨x,e⟩) _ rfl

theorem all_maps (f : I → I) :
    value f = if h : Function.Bijective f then
      ((Perm.sign (Equiv.ofBijective f h) : ℤˣ) : ℤ) else 0 := by
  split
  next h => exact coefficient (Equiv.ofBijective f h)
  next h => exact vanish h

variable {R : Type*} [CommRing R]

theorem project_all (g : (I → I) → R) :
    (∑ f : I → I, (value f : R) * g f) =
    ∑ σ : Perm I, ((σ.sign : ℤ) : R) * g σ := by
  let t := (univ : Finset (I → I)).filter Function.Bijective
  symm
  trans ∑ f ∈ t, (value f : R) * g f
  · refine sum_bij (fun (σ : Perm I) _ => (σ : I → I)) ?_ ?_ ?_ ?_
    · exact fun σ _ => mem_filter.mpr ⟨mem_univ _,σ.bijective⟩
    · exact fun σ _ τ _ e => Equiv.ext (congrFun e)
    · exact fun f v => ⟨Equiv.ofBijective f (mem_filter.mp v).2,mem_univ _,rfl⟩
    intro σ _
    rw [show value σ = (σ.sign : ℤ) from coefficient σ]
  apply sum_subset (subset_univ _)
  intro f _ e
  have g : ¬Function.Bijective f := fun h => e (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [vanish g,Int.cast_zero,zero_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.InvariantMask
