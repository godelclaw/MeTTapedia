import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceRectangle

/-!
# The two splits each use disjoint sets of tests
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}


theorem choices (he : Sym e) (hw : Cuts d e) (ht : t.Nonempty) {x : X} (hx : x ∈ s)
    (ih : ∀ y ∈ t, ReadOnce d e (block d a s x) (cell d e a t y)) :
    ReadOnce d e (block d a s x) t := by
  let u := block d a s x
  let w := t.image (cell d e a t)
  have h := pack false w (rect u) (accepts d e u) (ht.image _) ?_ ?_
  · apply h.change
    · rintro ⟨z,v⟩
      constructor
      · rintro ⟨V,hV,hz,hv⟩
        obtain ⟨y,_,rfl⟩ := mem_image.mp hV
        exact ⟨hz,(mem_filter.mp hv).1⟩
      rintro ⟨hz,hv⟩
      exact ⟨_,mem_image_of_mem _ hv,hz,self hv d e a⟩
    intro b
    simp only [foldGate,Bool.false_eq_true,ite_false]
    constructor
    · rintro ⟨V,hV,hv⟩
      obtain ⟨y,_,rfl⟩ := mem_image.mp hV
      exact restrict_outputs hv (filter_subset _ _)
    intro hh
    obtain ⟨y,hy,hn⟩ := narrow hx hh
    exact ⟨_,mem_image_of_mem _ hy,hn⟩
  · intro V hV W hW z hz hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hV
    obtain ⟨v,_,rfl⟩ := mem_image.mp hW
    exact (same_cell he hw (mem_filter.mp hz.2).2).trans
      (same_cell he hw (mem_filter.mp hu.2).2).symm
  intro V hV
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hV
  exact ih y hy

theorem obligations [Finite X] (hd : Sym d) (hc : Chain (Close d a)) (hs : s.Nonempty)
    (ht : t.Nonempty) (bound : ∀ y ∈ t, ∀ v ∈ t, y ≠ v → e y v ≤ a)
    (ih : ∀ x ∈ s, ReadOnce d e (block d a s x) t) :
    ReadOnce d e s t := by
  let w := s.toFinite.toFinset.image (block d a s)
  have hw (x) : x ∈ s.toFinite.toFinset ↔ x ∈ s := Set.Finite.mem_toFinset _
  have hn : w.Nonempty := ⟨_,mem_image_of_mem _ ((hw _).mpr hs.choose_spec)⟩
  have h := pack true w (fun u => rect u t) (fun u => accepts d e u t) hn ?_ ?_
  · apply h.change
    · rintro ⟨z,v⟩
      constructor
      · rintro ⟨U,hU,hz,hv⟩
        obtain ⟨x,_,rfl⟩ := mem_image.mp hU
        exact ⟨hz.1,hv⟩
      rintro ⟨hz,hv⟩
      exact ⟨_,mem_image_of_mem _ ((hw _).mpr hz),own hz d a,hv⟩
    intro b
    simp only [foldGate,ite_true]
    constructor
    · intro hh
      exact assemble hd hc ht bound fun x hx => hh _ (mem_image_of_mem _ ((hw _).mpr hx))
    rintro ⟨f,hf,ha⟩ U hU
    obtain ⟨x,_,rfl⟩ := mem_image.mp hU
    exact ⟨f,fun z hz => hf z hz.1,fun z hz v hv => ha z hz.1 v hv.1⟩
  · intro U hU V hV z hz hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hU
    obtain ⟨v,_,rfl⟩ := mem_image.mp hV
    exact (same_block hd hc hz.1.2).trans (same_block hd hc hu.1.2).symm
  intro U hU
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hU
  exact ih x ((hw _).mp hx)

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
