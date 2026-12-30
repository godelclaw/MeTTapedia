import Mettapedia.Combinatorics.WitnessRigidity.TriggerLift

/-!
# A pointwise injection carrying all exact intersection witnesses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I : Type} {S T : Finset I} {i j : I} {x y : Pair I}
variable {X : Finset (Pair I)} {b : Option Bool}

def Shift (u v : Option Bool) :=
  v = u ∨ (u = some true ∧ v = none) ∨ (u = none ∧ v = some false)

/-- Equal outputs on S distinguish all the words already distinguished on S.
Every subpattern of the active output is an exact directed cross on S,
with an empty reverse cross. -/
structure Embeds (S : Finset I) (X : Finset (Pair I)) (f : Pair I → Pair I) : Prop where
  separate : ∀ x ∈ X, ∀ y ∈ X, Same S (f x) (f y) → Same S x y
  shift : ∀ x ∈ X, ∀ j ∈ S, Shift (x j) (f x j)
  witness : ∀ x ∈ X, ∀ T : Finset I, (∀ j ∈ S, j ∈ T → f x j = some true) →
    ∃ y ∈ X, Realizes S T x y

theorem embed (S : Finset I) (X : Finset (Pair I)) : ∃ f, Embeds S X f := by
  induction S using Finset.induction_on generalizing X with
  | empty =>
    exact ⟨id,fun _ _ _ _ h => h,fun _ _ j hj => False.elim (notMem_empty j hj),
      fun x hx _ _ => ⟨x,hx,fun j hj => False.elim (notMem_empty j hj)⟩⟩
  | @insert i S hi ih =>
    choose g hg using fun b => ih (side X S i b)
    let c := letter X S i
    let f (x : Pair I) := Function.update (g (c x) x) i (c x)
    have h₀ (x) : f x i = c x := Function.update_self ..
    have h₁ (x j) (hj : j ∈ S) : f x j = g (c x) x j :=
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    have hs (x) (hx : x ∈ X) : x ∈ side X S i (c x) := side_self S i hx
    refine ⟨f,?_,?_,?_⟩
    · intro x hx y hy he
      have hc : c x = c y := by simpa only [h₀] using he i (mem_insert_self _ _)
      have ht : Same S (g (c x) x) (g (c x) y) := by
        intro j hj
        have h := he j (mem_insert_of_mem hj)
        rwa [h₁ x j hj,h₁ y j hj,← hc] at h
      have ht' := (hg _).separate x (hs _ hx) y (by rw [hc];exact hs _ hy) ht
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact recover hx hy ht' hc
      exact ht' _ hj
    · intro x hx j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [h₀]
        exact moves hx
      rw [h₁ _ _ hj]
      exact (hg _).shift x (hs _ hx) j hj
    intro x hx T ht
    have hu : ∀ j ∈ S, j ∈ T → g (c x) x j = some true := by
      intro j hj h
      rw [← h₁ _ _ hj]
      exact ht _ (mem_insert_of_mem hj) h
    obtain ⟨y,hy,hr⟩ := (hg _).witness x (hs _ hx) T hu
    exact lift_one hx hy (fun h => (h₀ x).symm.trans (ht _ (mem_insert_self _ _) h)) hr

variable [Fintype I] {f : Pair I → Pair I}

theorem Embeds.inj (h : Embeds univ X f) : Set.InjOn f X := by
  intro x hx y hy he
  funext j
  exact h.separate _ hx _ hy (by rw [he];exact fun _ _ => rfl) j (mem_univ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
