import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceOnce
import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceCrossing

/-!
# Rectangles of entries and their two kinds of split
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}


def rect (s : Set X) (t : Finset Y) := {z : X × Y | z.1 ∈ s ∧ z.2 ∈ t}

def accepts (d : X → X → P) (e : Y → Y → P) (s : Set X) (t : Finset Y)
    (b : X × Y → Bool) := Wins d e (fun x y => b (x,y) = true) s t

def ReadOnce (d : X → X → P) (e : Y → Y → P) (s : Set X) (t : Finset Y) :=
  Once (rect s t) (accepts d e s t)

theorem column [Finite X] (hs : s.Nonempty) (y : Y) : ReadOnce d e s {y} := by
  let w := s.toFinite.toFinset
  have hw (x) : x ∈ w ↔ x ∈ s := Set.Finite.mem_toFinset _
  have hn : w.Nonempty := ⟨_,(hw _).mpr hs.choose_spec⟩
  have h := pack true w (fun x => ({(x,y)} : Set (X × Y))) (fun x b => b (x,y) = true) hn
    (by simp) (fun x _ => Once.atom _)
  apply h.change
  · rintro ⟨x,v⟩
    simp [rect,hw]
  intro b
  simp only [foldGate,ite_true,hw]
  constructor
  · intro hh
    exact ⟨fun _ => y,fun x hx => ⟨mem_singleton_self _,hh x hx⟩,fun _ _ _ _ => Or.inl rfl⟩
  rintro ⟨f,hf,_⟩ x hx
  obtain ⟨hy,hb⟩ := hf x hx
  rwa [mem_singleton.mp hy] at hb

theorem narrow {x : X} (hx : x ∈ s) (h : Wins d e R (block d a s x) t) :
    ∃ y ∈ t, Wins d e R (block d a s x) (cell d e a t y) := by
  obtain ⟨f,hf,ha⟩ := h
  have hm := own hx d a
  refine ⟨f x,(hf _ hm).1,f,?_,ha⟩
  intro u hu
  refine ⟨mem_filter.mpr ⟨(hf u hu).1,?_⟩,(hf u hu).2⟩
  rcases ha x hm u hu with he|he
  · exact Or.inl he
  by_cases hn : x = u
  · exact Or.inl (congrArg f hn)
  exact Or.inr ⟨_,_,hn,hu.2.resolve_left hn,he⟩

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
