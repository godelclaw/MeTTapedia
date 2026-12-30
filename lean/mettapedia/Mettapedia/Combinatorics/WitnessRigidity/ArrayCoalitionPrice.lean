import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionSection

/-!
# Sharp message sizes for all minimum arrays, one budget or all at once
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I : Type} [Fintype I] {V A B : Finset (Finset I)}
variable {i x y : I} {d : ℕ} {u : Bool}
variable {C : Family I I} {t : ℕ}
variable {M : Type} [Fintype M]


theorem Family.section_of_grid (C : Family I I) (h : C.label = id) :
    FixedSection (Minimum (I := I)) (bit C.weight) joint :=
  ⟨C.tests,joint (C.tests fun _ => false),fun a =>
    ⟨C.minimal a,C.word h a,C.fixed a _⟩⟩

def AtBudget (I M : Type) (t : ℕ) :=
  ∃ (f : Finset (Finset I) → M) (g : (I → I → ℕ) → M → I → ℕ),
    ∀ V, Minimum V → ∀ i, g (joint V) (f V) i = visible V i t

def WholeTail (I M : Type) :=
  ∃ (f : Finset (Finset I) → M) (g : M → I → ℕ → ℕ),
    ∀ V, Minimum V → ∀ i t, 2 ≤ t → g (f V) i t = visible V i t

def WholeCurve (I M : Type) :=
  ∃ (f : Finset (Finset I) → M) (g : (I → I → ℕ) → M → I → ℕ → ℕ),
    ∀ V, Minimum V → ∀ i t, g (joint V) (f V) i t = visible V i t

theorem lower_price (C : Family I I) (hl : C.label = id)
    (ht : 2 ≤ t) (hu : t+2 ≤ C.weight) (h : AtBudget I M t) :
    2^Fintype.card I ≤ Fintype.card M := by
  obtain ⟨f,g,hg⟩ := h
  have he (a : I → Bool) (i : I) :=
    (hg _ (C.minimal a) i).trans (C.answer hl a i ht)
  have hi : Function.Injective (f ∘ C.tests) := by
    intro a b hab
    funext i
    apply tail_injective hu
    change f (C.tests a) = f (C.tests b) at hab
    rw [← he,← he,C.fixed a b,hab]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hi

theorem tail_iff (C : Family I I) (hl : C.label = id) :
    WholeTail I M ↔ 2^Fintype.card I ≤ Fintype.card M := by
  constructor
  · rintro ⟨f,g,hg⟩
    have := (C.valid fun _ => false).large
    apply lower_price C hl (by decide : 2 ≤ 2) (by omega)
    exact ⟨f,fun _ m i => g m i 2,fun V h i => hg V h i 2 (by decide)⟩
  intro hc
  obtain ⟨f,g,hg⟩ := ((C.section_of_grid hl).forget.recover (M := M)).mpr
    (by simpa [Fintype.card_fun] using hc)
  refine ⟨f,fun m i t => tailValue C.weight t (g () m i),fun V h i t ht => ?_⟩
  dsimp only
  rw [hg V h,(h.tight C).tail i ht]

theorem budget_iff (C : Family I I) (hl : C.label = id)
    (ht : 2 ≤ t) (hu : t+2 ≤ C.weight) :
    AtBudget I M t ↔ 2^Fintype.card I ≤ Fintype.card M := by
  refine ⟨lower_price C hl ht hu,fun hc => ?_⟩
  obtain ⟨f,g,hg⟩ := (tail_iff C hl).mpr hc
  exact ⟨f,fun _ m i => g m i t,fun V h i => hg V h i t ht⟩

theorem curve_iff (C : Family I I) (hl : C.label = id) :
    WholeCurve I M ↔ 2^Fintype.card I ≤ Fintype.card M := by
  constructor
  · rintro ⟨f,g,hg⟩
    have := (C.valid fun _ => false).large
    exact lower_price C hl (by decide : 2 ≤ 2) (by omega)
      (M := M) ⟨f,fun p m i => g p m i 2,fun V h i => hg V h i 2⟩
  intro hc
  obtain ⟨f,g,hg⟩ := ((C.section_of_grid hl).recover (M := M)).mpr
    (by simpa [Fintype.card_fun] using hc)
  refine ⟨f,fun p m => recover C.weight p (g p m),fun V h i t => ?_⟩
  dsimp only
  rw [hg V h,(h.tight C).recover_all]

theorem unanimous (C : Family I I) (h : Minimum V) (ht : C.weight ≤ t+1) (i : I) :
    visible V i t = 0 := by
  have := (C.valid fun _ => false).large
  rw [(h.tight C).tail i (by omega : 2 ≤ t),tailValue]
  split <;> omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
