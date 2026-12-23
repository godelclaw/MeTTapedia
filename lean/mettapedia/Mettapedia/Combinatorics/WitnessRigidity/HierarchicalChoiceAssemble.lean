import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceBlocks

/-!
# Gluing over a single partition, with choices indexed by the entire class
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}


theorem restrict_outputs {t' : Finset Y} (h : Wins d e R s t') (ht : t' ⊆ t) :
    Wins d e R s t := by
  obtain ⟨f,hf,ha⟩ := h
  exact ⟨f,fun x hx => ⟨ht (hf x hx).1,(hf x hx).2⟩,ha⟩

theorem assemble (hd : Sym d) (hc' : Chain (Close d a)) (ht : t.Nonempty)
    (bound : ∀ y ∈ t, ∀ v ∈ t, y ≠ v → e y v ≤ a)
    (h : ∀ x ∈ s, Wins d e R (block d a s x) t) : Wins d e R s t := by
  obtain ⟨y,hy⟩ := ht
  let pick := fun U : Set X => if h : Wins d e R U t then h.choose else fun _ => y
  let f := fun x => pick (block d a s x) x
  have ha (x) (hx : x ∈ s) : f x ∈ t ∧ R x (f x) := by
    unfold f pick
    rw [dite_eq_left (h x hx)]
    exact (h x hx).choose_spec.1 x (own hx d a)
  refine ⟨f,ha,?_⟩
  intro x hx z hz
  by_cases hc : Close d a x z
  · unfold f
    rw [← same_block hd hc' hc]
    unfold pick
    rw [dite_eq_left (h x hx)]
    exact (h x hx).choose_spec.2 x (own hx d a) z ⟨hz,hc⟩
  by_cases he : f x = f z
  · exact Or.inl he
  exact Or.inr ((bound _ (ha x hx).1 _ (ha z hz).1 he).trans
    (le_of_not_gt (fun hl => hc (Or.inr hl))))

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
