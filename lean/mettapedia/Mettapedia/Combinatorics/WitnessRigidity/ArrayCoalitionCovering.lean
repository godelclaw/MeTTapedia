import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionSymmetry

/-!
# Deterministic covering and exact reconstruction under a success threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

variable {X Y P M Z Ω : Type}
variable {ok : X → Prop} {view : X → Y} {side : X → P}
variable [Fintype Y] [Fintype M] [Fintype Ω]
variable [Nonempty Y] [Nonempty M] [Nonempty Z]
variable {R : Y → Z → Prop} {s : ℝ}


omit [Nonempty Y] in
theorem FixedSection.deterministic (h : FixedSection ok view side) (R : Y → Z → Prop) :
    (∃ (f : X → M) (g : P → M → Z), ∀ x, ok x → R (view x) (g (side x) (f x))) ↔
      ∃ D : Finset Z, D.card ≤ Fintype.card M ∧ ∀ y, ∃ z ∈ D, R y z := by
  obtain ⟨a,p,ha⟩ := h
  constructor
  · rintro ⟨f,g,hg⟩
    refine ⟨univ.image (g p),card_image_le.trans card_univ.le,fun y => ?_⟩
    obtain ⟨hok,he,hp⟩ := ha y
    have hh := hg _ hok
    rw [he,hp] at hh
    exact ⟨_,mem_image_of_mem _ (mem_univ (f (a y))),hh⟩
  rintro ⟨D,hd,hh⟩
  obtain ⟨f,g,hg⟩ := realize_code R hd
  exact ⟨fun x => f (view x),fun _ => g,fun x _ => hg _ (mem_covered.mpr (hh _))⟩

omit [Nonempty Y] in
theorem eq_coverage (D : Finset Y) : covered Eq D = D := by
  ext y
  simp [mem_covered]

omit [Nonempty M] in
theorem exact_chance :
    Attain M (@Eq Y) s ↔ s ≤ 1 ∧ (Fintype.card Y : ℝ)*s ≤ Fintype.card M := by
  constructor
  · rintro ⟨D,hd,he⟩
    rw [eq_coverage] at he
    have hh : (D.card : ℝ) ≤ Fintype.card Y := by exact_mod_cast card_le_univ D
    refine ⟨?_,he.trans (by exact_mod_cast hd)⟩
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card Y : ℝ))).mp
      ((he.trans hh).trans_eq (mul_one _).symm)
  rintro ⟨hs,hm⟩
  obtain ⟨D,_,he⟩ := exists_subset_card_eq
    (s := (univ : Finset Y)) (n := min (Fintype.card M) (Fintype.card Y))
    (by rw [card_univ]; exact min_le_right _ _)
  refine ⟨D,he.le.trans (min_le_left _ _),?_⟩
  rw [eq_coverage,he,Nat.cast_min]
  exact le_min hm ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (mul_one _))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
