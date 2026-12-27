import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Prod

/-!
# Ordered families of finite resource sets

Each outcome consumes one unit of each resource in its set. A resource occurs
consecutively along every chain. Taking a meet or join introduces no new resource.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
open Finset
open scoped Classical

variable {X V M : Type*} [Lattice X]

noncomputable section

structure Compatible (d : X → Finset V) : Prop where
  lower : ∀ x y, d (x ⊓ y) ⊆ d x ∪ d y
  upper : ∀ x y, d (x ⊔ y) ⊆ d x ∪ d y
  interval : ∀ {x y z}, x ≤ y → y ≤ z → ∀ {v}, v ∈ d x → v ∈ d z → v ∈ d y

structure Closed (s : Finset X) : Prop where
  lower : ∀ x ∈ s, ∀ y ∈ s, x ⊓ y ∈ s
  upper : ∀ x ∈ s, ∀ y ∈ s, x ⊔ y ∈ s

variable {s : Finset X} {d : X → Finset V} {v : V}

/-- One step excludes all outcomes consuming one saturated resource. -/
def avoid (s : Finset X) (d : X → Finset V) (v : V) :=
  s.filter fun x => v ∉ d x

omit [Lattice X] in
theorem mem_avoid {x : X} : x ∈ avoid s d v ↔ x ∈ s ∧ v ∉ d x := mem_filter

omit [Lattice X] in
theorem avoid_lt {x : X} (hx : x ∈ s) (hv : v ∈ d x) : avoid s d v ⊂ s :=
  ⟨filter_subset _ _,fun h => (mem_avoid.mp (h hx)).2 hv⟩

theorem Closed.avoid (hs : Closed s) (hd : Compatible d) (v : V) :
    Closed (avoid s d v) := by
  constructor
  · intro x hx y hy
    obtain ⟨hx,nx⟩ := mem_avoid.mp hx
    obtain ⟨hy,ny⟩ := mem_avoid.mp hy
    exact mem_avoid.mpr ⟨hs.lower x hx y hy,
      fun h => (mem_union.mp (hd.lower x y h)).elim nx ny⟩
  · intro x hx y hy
    obtain ⟨hx,nx⟩ := mem_avoid.mp hx
    obtain ⟨hy,ny⟩ := mem_avoid.mp hy
    exact mem_avoid.mpr ⟨hs.upper x hx y hy,
      fun h => (mem_union.mp (hd.upper x y h)).elim nx ny⟩

theorem Closed.bottom (hs : Closed s) (h : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  exact ⟨s.inf' h id, inf'_induction h id hs.lower (fun _ hx => hx),
    fun _ hy => inf'_le id hy⟩

def Hits (s : Finset X) (d : X → Finset V) (c : Finset V) : Prop :=
  ∀ x ∈ s, ∃ v ∈ c, v ∈ d x

/-- Each selected test has a private outcome that needs it. -/
structure Irredundant (s : Finset X) (d : X → Finset V) (c : Finset V) : Prop where
  hits : Hits s d c
  essential : ∀ v ∈ c, ∃ x ∈ s, v ∈ d x ∧ ∀ u ∈ c, u ∈ d x → u = v

end

end Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
