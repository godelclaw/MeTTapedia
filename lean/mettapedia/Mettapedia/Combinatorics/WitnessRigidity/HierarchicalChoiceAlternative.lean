import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceAssemble
import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceRefute

/-!
# A selection alternative for arbitrary request sets and finite answer alphabets
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}


theorem alternatives (hd : Sym d) (he : Sym e) (hw : Cuts d e)
    (R : X → Y → Prop) (s : Set X) (t : Finset Y) (ht : t.Nonempty) :
    Wins d e R s t ∨ Blocks d e R s t := by
  let pairs := (t ×ˢ t).filter fun z => z.1 ≠ z.2
  by_cases hp : pairs.Nonempty
  · obtain ⟨⟨y,v⟩,hmem,hmax⟩ := exists_max_image pairs (fun z => e z.1 z.2) hp
    let a := e y v
    obtain ⟨hyv,hne⟩ := mem_filter.mp hmem
    obtain ⟨hy,hv⟩ := mem_product.mp hyv
    have ha : ∃ y ∈ t, ∃ v ∈ t, y ≠ v ∧ e y v = a := ⟨y,hy,v,hv,hne,rfl⟩
    have bound (z) (hz : z ∈ t) (w) (hw : w ∈ t) (hne : z ≠ w) : e z w ≤ a :=
      hmax (z,w) (mem_filter.mpr ⟨mem_product.mpr ⟨hz,hw⟩,hne⟩)
    by_cases h : ∀ x ∈ s, Wins d e R (block d a s x) t
    · exact Or.inl (assemble hd (hw.requests y v hne) ht bound h)
    push Not at h
    obtain ⟨x,_,hx⟩ := h
    right
    apply refute (a := a) hd he hw (hw.requests y v hne) x
    intro w hwt
    have hl := proper he hw ha w
    have h' := alternatives hd he hw R (block d a s x) (cell d e a t w) ⟨w,self hwt d e a⟩
    exact h'.resolve_left (fun hn => hx (restrict_outputs hn (filter_subset _ _)))
  obtain ⟨y,hy⟩ := ht
  by_cases hw : ∀ x ∈ s, R x y
  · exact Or.inl ⟨fun _ => y,fun x hx => ⟨hy,hw x hx⟩,fun _ _ _ _ => Or.inl rfl⟩
  push Not at hw
  obtain ⟨x,hx,hb⟩ := hw
  refine Or.inr ⟨fun _ => x,?_,fun _ _ _ _ => Or.inl rfl⟩
  intro v hv
  have hh : v = y := by
    by_contra hn
    exact hp ⟨(v,y),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hy⟩,hn⟩⟩
  exact ⟨hx,hh.symm ▸ hb⟩
termination_by t.card
decreasing_by exact hl

theorem dichotomy [Finite Y] [Nonempty Y] (hd : Sym d) (he : Sym e) (hw : Cuts d e)
    (R : X → Y → Prop) :
    (∃ f, Rule d e R f) ∨ ∃ g, Counter d e R g := by
  let _ := Fintype.ofFinite Y
  rcases alternatives hd he hw R Set.univ univ univ_nonempty with ⟨f,hf,ha⟩|⟨g,hg,hb⟩
  · exact Or.inl ⟨f,fun x => (hf x trivial).2,fun x z => ha x trivial z trivial⟩
  exact Or.inr ⟨g,fun y => (hg y (mem_univ _)).2,fun y v => hb y (mem_univ _) v (mem_univ _)⟩

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
