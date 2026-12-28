import Mettapedia.Combinatorics.WitnessRigidity.SwitchFaceLabels

/-!
# A sharp bound for every nonzero number of interior labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

variable [Fintype L] [Fintype R] [Fintype M]
    {p : SwitchMenu.Cube (L × M) (R × M)} {t : M} {n : ℕ}
variable [Nonempty L] [Nonempty R] [Nonempty M]

theorem exact : Nonempty (Schedule (valid (L := L) (R := R) (M := M)) n) ↔
    Fintype.card L + Fintype.card R + 2 * Fintype.card M ≤ n+1 := by
  constructor
  · exact fun ⟨s⟩ => lower s
  intro hn
  have hc : Covers (valid (L := L) (R := R) (M := M)) univ := by
    intro x
    obtain ⟨w,hw⟩ := total x
    exact ⟨w,mem_univ _,hw⟩
  have hh := bound convex hc
  rw [card_univ,interior_count,Fintype.card_sum,Fintype.card_sum] at hh
  obtain ⟨s⟩ := hh
  have hp := Fintype.card_pos (α := M)
  exact ⟨s.weaken (by omega)⟩

theorem circuit [Fintype J] {e : Label L R M → J → Bool} (he : Code e) :
    Verifies (SwitchMenu.input (L × M) (R × M)) e valid 1 ∧
    (Selects (SwitchMenu.input (L × M) (R × M)) e valid n ↔
      Fintype.card L + Fintype.card R + 2 * Fintype.card M ≤ 2^n+1) :=
  ⟨(verify_iff SwitchMenu.read_order he).mpr convex,
    (select_iff SwitchMenu.read_order he).trans exact⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
