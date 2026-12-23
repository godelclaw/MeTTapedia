import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceAlternative

/-!
# Two elementary task families force every relevant sublevel relation to be transitive
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}


def Complete (d : X → X → P) (e : Y → Y → P) :=
  ∀ R, (∃ f, Rule d e R f) ∨ ∃ g, Counter d e R g

theorem requests (he : Sym e) (h : Complete d e) {y v : Y} (hn : y ≠ v) :
    Chain (Close d (e y v)) := by
  intro x u z hx hz
  by_cases hxz : x = z
  · exact Or.inl hxz
  let R (w : X) (a : Y) := (a = y ∧ w ≠ z) ∨ (a = v ∧ w ≠ x)
  rcases h R with ⟨f,hf,ha⟩|⟨g,hg,hb⟩
  · have hl : f x = y := (hf x).resolve_right (fun k => k.2 rfl) |>.1
    have hr : f z = v := (hf z).resolve_left (fun k => k.2 rfl) |>.1
    exfalso
    rcases hf u with hu|hu
    · have hnot : u ≠ z := hu.2
      have hh := ha u z
      rw [hu.1,hr] at hh
      exact (hz.resolve_left hnot).not_ge (hh.resolve_left hn)
    have hnot : x ≠ u := Ne.symm hu.2
    have hh := ha x u
    rw [hl,hu.1] at hh
    exact (hx.resolve_left hnot).not_ge (hh.resolve_left hn)
  have hl : g y = z := Classical.byContradiction fun hh => hg y (Or.inl ⟨rfl,hh⟩)
  have hr : g v = x := Classical.byContradiction fun hh => hg v (Or.inr ⟨rfl,hh⟩)
  have hh := hb v y
  rwa [hr,hl,he v y] at hh

theorem answers (hd : Sym d) (h : Complete d e) {x u : X} (hn : x ≠ u) :
    Chain (Fits e (d x u)) := by
  intro y v z hy hz
  by_cases hyz : y = z
  · exact Or.inl hyz
  let R (w : X) (a : Y) := (w = x → a = y) ∧ (w = u → a = z)
  rcases h R with ⟨f,hf,ha⟩|⟨g,hg,hb⟩
  · have hh := ha x u
    rwa [(hf x).1 rfl,(hf u).2 rfl] at hh
  have hl : g y = u := Classical.byContradiction fun hu => hg y ⟨fun _ => rfl,fun he => (hu he).elim⟩
  have hr : g z = x := Classical.byContradiction fun hx => hg z ⟨fun he => (hx he).elim,fun _ => rfl⟩
  by_cases hv : g v = x
  · have hh := hb y v
    rw [hl,hv,hd u x] at hh
    exact ((hh.resolve_left hn.symm).not_ge (hy.resolve_left (fun he =>
      hn (hv.symm.trans (he ▸ hl))))).elim
  have hu : g v = u := Classical.byContradiction fun hne =>
    hg v ⟨fun h => (hv h).elim,fun h => (hne h).elim⟩
  have hh := hb v z
  rw [hu,hr,hd u x] at hh
  exact ((hh.resolve_left hn.symm).not_ge (hz.resolve_left (fun he =>
    hv (he.symm ▸ hr)))).elim

theorem complete_iff [Finite Y] [Nonempty Y] (hd : Sym d) (he : Sym e) :
    Complete d e ↔ Cuts d e :=
  ⟨fun h => ⟨fun _ _ => requests he h,fun _ _ => answers hd h⟩,dichotomy hd he⟩

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
