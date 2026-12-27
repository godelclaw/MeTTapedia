import Mettapedia.Combinatorics.WitnessRigidity.ColourBiasBoundary

/-!
# Removing a vertex leaves the exterior and its restrictions in place
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourBias
open Finset DynamicCover Profile
open scoped Classical

variable {V Ω : Type*}

structure Net (V : Type*) where
  adj : V → Finset V
  out : ∀ i, i ∉ adj i
  rev : ∀ {i j}, i ∈ adj j → j ∈ adj i

instance : LE (Net V) := ⟨fun G H => ∀ i, G.adj i ⊆ H.adj i⟩

namespace Net

variable {P : Family V} {G H : Net V} {v u : V}

theorem symm (G : Net V) (x y : V) : y ∈ G.adj x ↔ x ∈ G.adj y := ⟨G.rev,G.rev⟩

def good (G : Net V) (P : Family V) : Family V :=
  fun x => P x ∧ ∀ a, ∀ b ∈ G.adj a, x a ≠ x b

noncomputable def drop (G : Net V) (v : V) : Net V where
  adj a := (G.adj a).filter (fun b => a ≠ v ∧ b ≠ v)
  out a h := G.out _ (mem_filter.mp h).1
  rev := by
    intro i j h
    obtain ⟨mem,hj,hi⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨G.rev mem,hi,hj⟩

theorem drop_le (G : Net V) (v : V) : G.drop v ≤ G :=
  fun _ => filter_subset _ _

theorem forget (G : Net V) (v u : V) : v ∉ (G.drop v).adj u := by simp [drop]

theorem free (G : Net V) (h : Free P v) : Free ((G.drop v).good P) v := by
  rintro x y eq ⟨px,ok⟩
  refine ⟨h x y eq px,fun a b hb => ?_⟩
  have ne := (mem_filter.mp hb).2
  rw [← eq a ne.1,← eq b ne.2]
  exact ok a b hb

theorem delete (G : Net V) (v : V) (P : Family V) (x : V → Colour) :
    G.good P x ↔ (G.drop v).good P x ∧ ∀ u ∈ G.adj v, x u ≠ x v := by
  constructor
  · rintro ⟨px,h⟩
    exact ⟨⟨px,fun i j e => h i j (G.drop_le v i e)⟩,fun i hi => h i _ (G.rev hi)⟩
  rintro ⟨⟨px,h⟩,all⟩
  refine ⟨px,fun i j e => ?_⟩
  by_cases a : i = v
  · subst i; exact Ne.symm (all j e)
  by_cases b : j = v
  · subst j; exact all i (G.rev e)
  exact h i j (mem_filter.mpr ⟨e,a,b⟩)

theorem swap (G : Net V) (P : Family V) (s : Finset V) (x : V → Colour) :
    ban (G.good P) s x = G.good (ban P s x) := by
  funext y
  simp only [ban,good]
  apply propext
  tauto

end Net

end Mettapedia.Combinatorics.WitnessRigidity.ColourBias
