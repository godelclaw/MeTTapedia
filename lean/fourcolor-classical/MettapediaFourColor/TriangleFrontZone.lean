import MettapediaFourColor.TriangleFrontSweep

/-!
# Selecting the fourth-colour class from a geometric region

The initial region may have adjacent vertices. In the region complement
a seeded triangle forces three names. A vertex touching all three names
must be selected, so none of its neighbours may be selected. Repeating
the restriction preserves exactly the possible supports, even if a sweep
only reached part of the complement.
-/
namespace FourColor.TriangleFront
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A X : Finset V} (T : Seed G A)

def Supports (G : SimpleGraph V) (X : Finset V) : Prop :=
  Independent G X ∧ (Outside G X).Colorable 3

def Required (x : V) : Prop := ∀ i, ∃ y, G.Adj x y ∧ Signal T y i

/-- The excluded vertices may be any subset of the proposed region. -/
theorem mandatory (possible : Supports G X) (inside : X ⊆ A)
    {x : V} (hit : Required T x) : x ∈ X := by
  classical
  by_contra kept
  obtain ⟨C⟩ := possible.2
  let c (v : V) : Fin 3 := if h : v ∈ X then 0 else C ⟨v,h⟩
  have separate (u v) (hu : u ∉ X) (hv : v ∉ X) (e : G.Adj u v) : c u ≠ c v := by
    simp only [c,dite_eq_right hu,dite_eq_right hv]
    exact C.valid (show (Outside G X).Adj ⟨u,hu⟩ ⟨v,hv⟩ from e)
  have out (u) (h : u ∉ A) : u ∉ X := fun m => h (inside m)
  have proper (u v) (hu : u ∉ A) (hv : v ∉ A) := separate u v (out u hu) (out v hv)
  have inj : Function.Injective (fun i => c (T.vertex i)) := by
    intro i j eq
    by_contra ne
    exact proper _ _ (T.kept i) (T.kept j) (T.triangle i j ne) eq
  obtain ⟨i,matchColour⟩ := (Finite.surjective_of_injective inj) (c x)
  obtain ⟨y,e,h⟩ := hit i
  exact separate _ _ kept (out y (signal_kept T h)) e
    (matchColour.symm.trans (forced T c proper h).symm)

namespace Sweep
variable [DecidableEq V] (star : V → List V) (visits : List V)

/-- A finite sweep only needs to find three actual contacts. -/
def hit (r : State V) (x : V) : Prop :=
  ∀ i : Fin 3, ∃ y ∈ star x, r.lookup y = some i

instance (r : State V) (x : V) : Decidable (hit star r x) := by
  unfold hit
  infer_instance

def trim : Finset V :=
  A.filter fun x => ¬ ∃ y ∈ star x, hit star (run T star visits) y

variable (edges : ∀ v w, w ∈ star v → G.Adj v w)
include edges

theorem must (possible : Supports G X) (inside : X ⊆ A) {v : V}
    (seen : hit star (run T star visits) v) : v ∈ X := by
  apply mandatory T possible inside
  intro i
  obtain ⟨y,h,e⟩ := seen i
  exact ⟨y,edges v y h,read_lookup T (sound T star edges visits) e⟩

theorem trim_iff (possible : Supports G X) :
    X ⊆ A ↔ X ⊆ trim T star visits := by
  constructor
  · intro inside x hx
    refine Finset.mem_filter.mpr ⟨inside hx,?_⟩
    rintro ⟨y,edge,seen⟩
    exact possible.1 x hx y (must T star visits edges possible inside seen) (edges _ _ edge)
  · exact fun sub => sub.trans (Finset.filter_subset _ _)

/-- If all survivors are forced, there is at most one support in the zone.
Existence still requires an independent set and reconstruction. -/
theorem unique_support (possible : Supports G X) (inside : X ⊆ A)
    (all : ∀ x ∈ A, hit star (run T star visits) x) : X = A :=
  Finset.Subset.antisymm inside (fun x hx => must T star visits edges possible inside (all x hx))

end Sweep
end FourColor.TriangleFront
