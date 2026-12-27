import Mettapedia.Combinatorics.WitnessRigidity.MenuForceRetain

/-!
# One seed per component suffices for proper three-colourings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuForce
open Finset DynamicCover Profile Priced SpokeFit
open scoped Classical

variable {V : Type*} {L D : Finset (V → Colour)} {s t : Finset V} {x y : V → Colour}

open Relation

def Reaches (E : V → V → Prop) (s : Finset V) :=
  ∀ v, ∃ u ∈ s, ReflTransGen E u v

variable {E : V → V → Prop}

theorem Reaches.all (h : Reaches E s) (sub : s ⊆ t)
    (closed : ∀ u ∈ t, ∀ v, E u v → v ∈ t) (v : V) : v ∈ t := by
  obtain ⟨u,hu,path⟩ := h v
  induction path with
  | refl => exact sub hu
  | tail _ e ih => exact closed _ ih _ e

variable [Fintype V]

theorem Reaches.expose (h : Reaches E s) (proper : ∀ y ∈ L, Proper E y) :
    Expose L s := by
  intro y _ t st small
  have move : ∃ u ∈ t, ∃ v ∉ t, E u v := by
    by_contra! no
    apply small
    exact eq_univ_of_forall (h.all st fun u hu v e => by
      by_contra hv
      exact no u hu v hv e)
  obtain ⟨u,hu,v,hv,e⟩ := move
  refine ⟨v,hv,y u,?_⟩
  intro z hz same
  rw [← same _ hu]
  exact (proper z hz u v e).symm

theorem Reaches.weighted (h : Reaches E s) (proper : ∀ y ∈ L, Proper E y)
    (w : (V → Colour) → ℕ) :
    ∃ D ⊆ L, Seed D univ ∧ 2^s.card * ∑ y ∈ L, w y ≤ 3^s.card * ∑ y ∈ D, w y :=
  (h.expose proper).weighted w

theorem Reaches.width {X Y : Type*} [Fintype X] {R : X → Y → Prop}
    (h : Reaches E s) (input : (V → Colour) → X) (output : (V → Colour) → Y)
    (ok : ∀ x y, R (input x) (output y) ↔ Row E x y) :
    2^s.card * hits (Proper E) ≤ 3^s.card * freeWidth R univ := by
  let L := univ.filter (Proper E)
  have legal : ∀ y ∈ L, Proper E y := fun _ h => (mem_filter.mp h).2
  apply (h.expose legal).width input output
  intro x y hy
  rw [ok]
  simp [Avoid,Row,legal _ hy]

theorem Reaches.ratio (h : Reaches E s) :
    2^s.card * hits (Proper E) ≤ 3^s.card * freeWidth (Row E) univ :=
  h.width id id fun _ _ => Iff.rfl

end Mettapedia.Combinatorics.WitnessRigidity.MenuForce
