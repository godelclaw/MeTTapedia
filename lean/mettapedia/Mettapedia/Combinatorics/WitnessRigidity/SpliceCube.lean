import Mettapedia.Combinatorics.WitnessRigidity.SpliceStable

/-!
# From source selection to orientations of a Boolean cube
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset CrossRead SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} {U : Bits I → Finset I} {d : Bits I → Bits I}
variable {x y z : Bits I} {S T : Finset I} {i j : I}

def directions (U : Bits I → Finset I) (x : Bits I) (i : I) := xor (x i) (mask U x i)

def CubePair (d : Bits I → Bits I) :=
  ∀ x y, x ≠ y → ∃ i, x i ≠ y i ∧ d x i ≠ d y i

def InFace (S : Finset I) (z x : Bits I) := ∀ j, j ∉ S → x j = z j

def Pattern (d : Bits I → Bits I) (S : Finset I) (z : Bits I) (T : Finset I) (x : Bits I) :=
  InFace S z x ∧ ∀ j ∈ S, d x j = decide (j ∈ T)

def UniqueSinks (d : Bits I → Bits I) :=
  ∀ S z, ∃! x, Pattern d S z ∅ x

theorem pair_iff : CubePair (directions U) ↔ Separated (mask U) := by
  unfold CubePair Separated
  apply forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
    exists_congr fun i => and_congr_right fun hi => ?_
  unfold directions
  cases hx : x i <;> cases hy : y i <;> cases hu : mask U x i <;> cases hv : mask U y i <;>
    simp_all

theorem consistent (h : CubePair d) (x : Bits I) (i : I) :
    d x i ≠ d (toggle i x) i := by
  obtain ⟨j,hj,he⟩ := h x (toggle i x) (by
    intro hh
    have := congrFun hh i
    simp at this)
  have hh : j = i := by
    by_contra hn
    exact hj (toggle_else hn x).symm
  exact hh ▸ he

theorem Pattern.unique (h : CubePair d)
    (hx : Pattern d S z T x) (hy : Pattern d S z T y) : x = y := by
  by_contra hn
  obtain ⟨j,hj,he⟩ := h _ _ hn
  by_cases hh : j ∈ S
  · exact he ((hx.2 _ hh).trans (hy.2 _ hh).symm)
  · exact hj ((hx.1 _ hh).trans (hy.1 _ hh).symm)

variable [Fintype I]

theorem separated_sinks (h : Separated (mask U)) : UniqueSinks (directions U) := by
  intro S z
  let p := fun i (b : Bool) => if i ∈ S then b else z i
  obtain ⟨x,hx,_⟩ := h.resolves p
  have hh : Pattern (directions U) S z ∅ x := by
    constructor
    · intro i hi
      simpa [p,hi] using (hx i).symm
    · intro i hi
      have he : mask U x i = x i := by simpa [p,hi] using hx i
      simp [directions,he]
  exact ⟨x,hh,fun _ hy => Pattern.unique (pair_iff.mpr h) hy hh⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
