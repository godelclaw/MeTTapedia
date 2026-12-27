import Mettapedia.Combinatorics.WitnessRigidity.TaggedWitnessRank

/-!
# Support restrictions suffice for constant prices and for ordinary rank
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
open Finset Priced
open scoped Classical

variable {W X I : Type*} {R : W → X → Prop} {tag : X → I}
variable {t : Finset W} {pin : I → W → W}

open Profile

structure Pins (R : W → X → Prop) (t : Finset W)
    (tag : X → I) (pin : I → W → W) : Prop where
  mem : ∀ i w, w ∈ t → pin i w ∈ t
  test : ∀ i w, w ∈ t → (∃ y, slice R tag i w y) → ∀ x, R (pin i w) x ↔ slice R tag i w x

theorem Pins.constant (h : Pins R t tag pin) :
    Localize R (fun _ _ => (0 : ℕ)) t tag pin :=
  ⟨h.mem,h.test,fun _ _ _ _ _ _ _ _ _ => le_rfl⟩

theorem Pins.free [Fintype I] (h : Pins R t tag pin) :
    freeWidth R t = ∑ i, freeWidth (slice R tag i) t :=
  h.constant.exact

variable (K : Type*) [Field K]

theorem slice_matrix (R : W → X → Prop) (tag : X → I) (i : I) :
    table K (slice R tag i) = piece (table K R) tag i := by
  ext w x
  by_cases e : tag x = i <;> simp [Profile.table,piece,slice,e]

variable [Fintype W]

theorem Pins.row (h : Pins R univ tag pin) (i : I) (w : W) :
    (piece (table K R) tag i).row w ∈ space (table K R) := by
  rw [← slice_matrix]
  by_cases ok : ∃ y, slice R tag i w y
  · have eq : (table K (slice R tag i)).row w = (table K R).row (pin i w) := by
      funext x
      simp only [Matrix.row,Profile.table,Matrix.of_apply,h.test i w (mem_univ _) ok]
    rw [eq]
    exact row_mem _ _
  push Not at ok
  have eq : (table K (slice R tag i)).row w = 0 := by
    funext x
    simp [Matrix.row,Profile.table,ok]
  rw [eq]
  exact Submodule.zero_mem _

theorem Pins.rank [Fintype I] [Fintype X] (h : Pins R univ tag pin) :
    (table K R).rank = ∑ i, (table K (slice R tag i)).rank := by
  simp only [slice_matrix]
  exact (rank_iff _ _).mpr (h.row K)

end Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
