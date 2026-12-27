import Mettapedia.Combinatorics.WitnessRigidity.PriceResolutionIntervals
import Mettapedia.Combinatorics.WitnessRigidity.PriceRegisterPrefix

/-!
# An exact tradeoff between distinct history charges and retained words
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
open Finset Priced SpokeFit TropicalMenu PatternRate
open scoped Classical

variable {I W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w : I → W} {x : I → X} {δ : ℝ} {n m k : ℕ}
variable [Fintype W] {r : ℕ}

open PriceRegister

theorem finite_test (W : Type*) [Fintype W] (n k r : ℕ) :
    (∃ f : (Fin n → W) → Fin k,
      width (repeatTest PriceRegister.full n) (bill (fun w => (f w).val)) univ ≤ r) ↔
      Fintype.card W ^ n ≤ k*r := by
  constructor
  · rintro ⟨f,h⟩
    by_contra! e
    have cmp : (univ : Finset (Fin k)).card * r < (univ : Finset (Fin n → W)).card :=
      by simpa [Fintype.card_fun] using e
    obtain ⟨j,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun i _ => mem_univ (f i)) cmp
    apply many.not_ge
    apply width_le_iff.mp h _ (subset_univ _)
    apply PriceRegister.private_iff.mpr
    intro u hu v hv
    exact congrArg Fin.val ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  intro h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n → W) ≤ Fintype.card (Fin k × Fin r) by
      simpa [Fintype.card_fun] using h)
  refine ⟨fun u => (e u).1,width_le_iff.mpr ?_⟩
  intro s _ a
  let f (x : s) := (e x).2
  have inj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (e.injective (Prod.ext (Fin.ext
      (PriceRegister.private_iff.mp a _ x.property _ y.property)) he))
  simpa using Fintype.card_le_of_injective f inj

/-- Arbitrary real charges with at most k distinct values cannot improve
on the same finite bound. -/
theorem arbitrary (W : Type*) [Fintype W] (n k r : ℕ) :
    (∃ (f : (Fin n → W) → Fin k) (t : Fin k → ℝ),
      width (repeatTest PriceRegister.full n)
        (shift (total mismatch n) (t ∘ f)) univ ≤ r) ↔
      Fintype.card W ^ n ≤ k*r := by
  constructor
  · rintro ⟨f,t,h⟩
    apply (finite_test W n k r).mp
    refine ⟨f,width_le_iff.mpr ?_⟩
    intro s sub p
    apply width_le_iff.mp h _ sub
    intro u hu
    refine ⟨u,fun _ => trivial,fun v hv _ le => ?_⟩
    have eq : f v = f u := Fin.ext (PriceRegister.private_iff.mp p _ hv _ hu)
    simp only [shift,Function.comp_apply,eq,same,add_le_add_iff_right] at le
    by_contra ne
    exact (diff ne).not_ge le
  intro h
  obtain ⟨f,up⟩ := (finite_test W n k r).mpr h
  exact ⟨f,fun j => (n+1 : ℝ) * j.val,up⟩

end Mettapedia.Combinatorics.WitnessRigidity.PriceResolution
