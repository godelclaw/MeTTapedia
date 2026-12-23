import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceBlocks

/-!
# Gluing all counterrules inside one request class
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}


theorem refute (hd : Sym d) (he : Sym e) (hw : Cuts d e)
    (hs : Chain (Close d a)) (x : X)
    (h : ∀ y ∈ t, Blocks d e R (block d a s x) (cell d e a t y)) :
    Blocks d e R s t := by
  let U := block d a s x
  let pick := fun V : Finset Y => if h : Blocks d e R U V then h.choose else fun _ => x
  let g := fun y => pick (cell d e a t y) y
  have ha (y) (hy : y ∈ t) : g y ∈ U ∧ ¬ R (g y) y := by
    unfold g pick U
    rw [dite_eq_left (h y hy)]
    exact (h y hy).choose_spec.1 y (self hy d e a)
  refine ⟨g,fun y hy => ⟨(ha y hy).1.1,(ha y hy).2⟩,?_⟩
  intro y hy v hv
  by_cases hc : Together d e a y v
  · unfold g
    rw [← same_cell he hw hc]
    unfold pick U
    rw [dite_eq_left (h y hy)]
    exact (h y hy).choose_spec.2 y (self hy d e a) v (mem_filter.mpr ⟨hv,hc⟩)
  have hl := hs _ _ _ (swap hd (ha y hy).1.2) (ha v hv).1.2
  by_cases hn : g y = g v
  · exact Or.inl hn
  exact Or.inr (lt_of_not_ge (fun hm => hc (Or.inr ⟨_,_,hn,hl.resolve_left hn,hm⟩)))

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
