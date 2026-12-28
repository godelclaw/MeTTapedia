import Mettapedia.Combinatorics.WitnessRigidity.SwitchFaceBound

/-!
# A sharp endpoint-only family on a rectangular array of bits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

variable [Fintype L] [Fintype M] [Nonempty L] [Nonempty M]
    {S : Finset L} {U : Finset M} {x y : Finset (L × M)} {t : M} {i : L} {n : ℕ}

omit [Nonempty L] [Nonempty M] in
theorem active_left (i : L) : active (⊥ : Finset (L × M)) (.inl i) := by
  intro t
  exact notMem_empty _

omit [Nonempty M] in
theorem active_right (t : M) : active (⊤ : Finset (L × M)) (.inr t) :=
  ⟨fun _ => ⟨t,mem_univ _⟩,Classical.arbitrary L,mem_univ _⟩

omit [Nonempty M] in
theorem axis_bound :
    Nonempty (Schedule (active (L := L) (M := M)) (Fintype.card L + Fintype.card M)) := by
  have hh : Covers (active (L := L) (M := M)) univ := by
    intro x
    obtain ⟨w,hw⟩ := some_active x
    exact ⟨w,mem_univ _,hw⟩
  have hu := cover_ends active_convex hh (by
    intro w _
    cases w
    · exact Or.inl (active_left _)
    · exact Or.inr (active_right _))
  rwa [card_univ,Fintype.card_sum] at hu

theorem axis_exact : Nonempty (Schedule (active (L := L) (M := M)) n) ↔
    Fintype.card L + Fintype.card M ≤ n := by
  constructor
  · rintro ⟨s⟩
    exact (peak s).trans (s.bound _)
  · intro hn
    obtain ⟨s⟩ := axis_bound (L := L) (M := M)
    exact ⟨s.weaken hn⟩

theorem axis_circuit [Fintype J] {e : L ⊕ M → J → Bool} (he : Code e) :
    Verifies wires e active 1 ∧
    (Selects wires e active n ↔ Fintype.card L + Fintype.card M ≤ 2^n) :=
  ⟨(verify_iff wires_read he).mpr active_convex,(select_iff wires_read he).trans axis_exact⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
