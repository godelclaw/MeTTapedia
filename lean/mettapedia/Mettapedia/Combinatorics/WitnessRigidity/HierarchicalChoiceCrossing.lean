import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceTests

/-!
# A rule and a counterrule meet exactly once
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}


theorem unique_crossing [Finite Y] [Nonempty Y] {h : Y → Y}
    (hc : ∀ y v, h y = h v ∨ e (h y) (h v) < e y v) :
    ∃! y, h y = y := by
  let _ := Fintype.ofFinite Y
  obtain ⟨y,_,hy⟩ := exists_min_image (univ : Finset Y) (fun y => e y (h y)) univ_nonempty
  have he : h y = h (h y) := (hc y (h y)).resolve_right
    (not_lt.mpr (hy _ (mem_univ _)))
  refine ⟨h y,he.symm,?_⟩
  intro z hz
  have hh := hc z (h y)
  rw [hz,← he] at hh
  exact hh.resolve_right (lt_irrefl _)

theorem crossing [Finite Y] [Nonempty Y] {f : X → Y} {g : Y → X}
    (hf : ∀ y v, f (g y) = f (g v) ∨ e (f (g y)) (f (g v)) ≤ d (g y) (g v))
    (hg : ∀ y v, g y = g v ∨ d (g y) (g v) < e y v) :
    ∃! y, f (g y) = y := by
  refine unique_crossing (e := e) (h := f ∘ g) ?_
  intro y v
  rcases hg y v with h|h
  · exact Or.inl (congrArg f h)
  exact (hf y v).imp_right fun hh => hh.trans_lt h

theorem no_counter [Fintype Y] [Nonempty Y] (hd : Sym d) (he : Sym e) (hw : Cuts d e) :
    Wins d e R s univ ↔ ¬ ∃ g, Counter d e R g ∧ Set.range g ⊆ s := by
  constructor
  · rintro ⟨f,hf,ha⟩ ⟨g,⟨hg,hb⟩,hi⟩
    have hh (y) := hi (Set.mem_range_self y)
    obtain ⟨y,hy,_⟩ := crossing (fun y v => ha _ (hh y) _ (hh v)) hb
    have h := (hf _ (hh y)).2
    rw [hy] at h
    exact hg y h
  intro h
  apply (alternatives hd he hw R s univ univ_nonempty).resolve_right
  rintro ⟨g,hg,hb⟩
  apply h
  refine ⟨g,⟨fun y => (hg y (mem_univ _)).2,fun y v => hb y (mem_univ _) v (mem_univ _)⟩,?_⟩
  rintro _ ⟨y,rfl⟩
  exact (hg y (mem_univ _)).1

theorem small_test [Fintype Y] [Nonempty Y] (hd : Sym d) (he : Sym e) (hw : Cuts d e) :
    (∃ f, Rule d e R f) ↔
      ∀ u : Finset X, u.card ≤ Fintype.card Y → Wins d e R (u : Set X) univ := by
  constructor
  · rintro ⟨f,hf,ha⟩ u _
    exact ⟨f,fun x _ => ⟨mem_univ _,hf x⟩,fun x _ z _ => ha x z⟩
  intro h
  apply (dichotomy hd he hw R).resolve_right
  rintro ⟨g,hg⟩
  apply (no_counter hd he hw).mp (h (univ.image g) card_image_le)
  exact ⟨g,hg,by simp⟩

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
