import Mettapedia.Combinatorics.WitnessRigidity.TriggerCopies

/-!
# The cost of hiding a prescribed set of labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {E K : Type} [Fintype E] {r g : ℕ}

/-- A fixed collection of fibers prevents singleton intersections on U
simultaneously. The same collection rules out multiple hits inside U. -/
theorem obstruction (U : Finset E) (r : ℕ) :
    ∃ F : Fin (2^(r*U.card)) → Column E r, ∀ a : Setting E r,
      ∃ k, center a ∈ F k ∧ U ⊆ missing (F k) a ∧
        ∀ y ∈ F k, ∀ i, i.1 ∈ U → ¬ Hit a y i := by
  let T := U ×ˢ (univ : Finset (Fin r))
  let p (y : Word E r) : Bits T := fun i => y i
  let e : Bits T ≃ Fin (2^(r*U.card)) :=
    Fintype.equivOfCardEq (by simp only [Bits,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,Fintype.card_coe,T,card_product,card_univ,mul_comm])
  let F (k) := univ.filter fun y => e (p y) = k
  refine ⟨F,fun a => ?_⟩
  let k := e (p (center a))
  have hd : center a ∈ F k := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hn : ∀ y ∈ F k, ∀ i, i.1 ∈ U → ¬ Hit a y i := by
    intro y hy i hi h
    have he := e.injective (show e (p y) = e (p (center a)) from (mem_filter.mp hy).2)
    have hc : y i = center a i :=
      congrFun he ⟨i,mem_product.mpr ⟨hi,mem_univ _⟩⟩
    have ht := h.2
    simp [hc,center,h.1] at ht
  refine ⟨k,hd,?_,hn⟩
  intro u hu
  refine mem_missing.mpr ⟨hd,?_⟩
  rintro ⟨y,hy,i,rfl,h,_⟩
  exact hn y hy i hu h

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
