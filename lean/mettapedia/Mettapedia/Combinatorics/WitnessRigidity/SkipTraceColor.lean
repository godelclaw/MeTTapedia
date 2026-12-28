import Mettapedia.Combinatorics.WitnessRigidity.SkipTraceSlice

/-!
# Leaving one color class free after an adaptive observation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
open Finset CrossMass CrossRead SkipLaw
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable [Fintype B]
variable [Fintype I]
variable {side : I → Bool} {t : Bool} {O : Bits I → Finset I}

def Across (G : I → I → Prop) (side : I → Bool) := ∀ i j, G i j → side i ≠ side j

def fixedSide (G : I → I → Prop) (side : I → Bool) (t : Bool)
    (O : Bits I → Finset I) (x : Bits I) :=
  univ.filter fun i => i ∈ O x ∨ side i ≠ t ∨ ¬ Clear G x i

omit [Fintype B] in
theorem free_iff : i ∉ fixedSide G side t O x ↔
    i ∉ O x ∧ side i = t ∧ Clear G x i := by
  simp [fixedSide,not_or]

omit [Fintype B] in
theorem fixed_contains (G : I → I → Prop) (side : I → Bool) (t : Bool)
    (O : Bits I → Finset I) (x : Bits I) : O x ⊆ fixedSide G side t O x :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _,Or.inl hi⟩

omit [Fintype B] in
theorem fixed_unblocked (hs : Across G side)
    (hi : i ∉ fixedSide G side t O x) :
    Unblocked G (fixedSide G side t O x) x i := by
  obtain ⟨_,hg,hc⟩ := free_iff.mp hi
  intro k hk
  exact ⟨mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl (fun h => hs _ _ hk (hg.trans h.symm)))⟩,
    hc k hk⟩

omit [Fintype B] in
theorem fixed_stable (hs : Across G side) (t : Bool) (ho : Stable O) :
    Stable (fixedSide G side t O) := by
  intro x y he
  have hh := ho x y fun _ hi => he _ (fixed_contains G side t O x hi)
  ext i
  rw [← not_iff_not,free_iff,free_iff,hh]
  by_cases hi : side i = t
  · have hc : Clear G y i ↔ Clear G x i := by
      exact forall_congr' fun j => forall_congr' fun hj => by
        have hn : side j ≠ t := fun h => hs _ _ hj (hi.trans h.symm)
        rw [he j (by simp [fixedSide,hn])]
    rw [hc]
  · simp [hi]

def shared (d : B → Block I) (a c : B) (x : Bits I) :=
  ((d a).reads x ∩ (d c).reads x) \ outside d a c x

def onSide (side : I → Bool) (t : Bool) (x : Bits I) (S : Finset I) :=
  (S.filter fun i => x i = true ∧ side i = t).card

def off (x : Bits I) (S : Finset I) := (S.filter fun i => x i = false).card

def zeros (d : B → Block I) (a c : B) (x : Bits I) := off x (shared d a c x)

def hits (d : B → Block I) (a c : B) (side : I → Bool) (t : Bool) (x : Bits I) :=
  onSide side t x (shared d a c x)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
