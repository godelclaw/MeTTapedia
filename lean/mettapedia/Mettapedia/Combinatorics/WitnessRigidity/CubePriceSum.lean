import Mettapedia.Combinatorics.WitnessRigidity.CubePriceSplit

/-!
# Every interval partition integrates the same signed point weights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubePrice
open Finset IntervalBoxes
open scoped Classical

variable {U B : Type*} [Fintype U] [DecidableEq U] [Fintype B]

omit [DecidableEq U] in
theorem rigid {c : Cube U} (h : free c = 0) : ∃ x, c = fixed x := by
  have e : ∀ i, ∃ b, c i = some b := by
    intro i
    cases a : c i with
    | some b => exact ⟨b,rfl⟩
    | none =>
      have d : 0 < free c := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,a⟩⟩
      omega
  choose x hx using e
  exact ⟨x,funext hx⟩

omit [Fintype U] [DecidableEq U] in
theorem fits_fixed (x y : U → Bool) : fits (fixed x) y ↔ x = y := by
  simp [fits,fixed,accepts,funext_iff]

theorem integrate (k : ℤ) (r : ℕ) (c : Cube U) :
    measure k r c = ∑ x : U → Bool, if fits c x then measure k r (fixed x) else 0 := by
  suffices ∀ n : ℕ, ∀ d : Cube U, free d = n →
      measure k r d = ∑ x, if fits d x then measure k r (fixed x) else 0 from this _ c rfl
  intro n
  induction n with
  | zero =>
    intro d hd
    obtain ⟨x,rfl⟩ := rigid hd
    simp [fits_fixed]
  | succ n ih =>
    intro d hd
    have pos : 0 < free d := by omega
    obtain ⟨u,hu⟩ := card_pos.mp pos
    have a := (mem_filter.mp hu).2
    have e (b : Bool) : free (force d u b) = n := by
      have g := free_force a b
      omega
    rw [additive k r a,ih _ (e true),ih _ (e false),← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases q : fits d x <;> cases b : x u <;> simp [fits_force a,q,b]

noncomputable def integral (k : ℤ) (r : ℕ) (F : (U → Bool) → Prop) : ℤ :=
  ∑ x, if F x then measure k r (fixed x) else 0

theorem identity (k : ℤ) (r : ℕ) {F : (U → Bool) → Prop} {C : B → Cube U}
    (h : DisjointCover F C) : integral k r F = ∑ b, measure k r (C b) := by
  unfold integral
  conv_rhs => arg 2; ext b; rw [integrate]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases a : F x
  · obtain ⟨i,hi⟩ := (h.1 x).mp a
    rw [Fintype.sum_eq_single i]
    · simp [hi,a]
    intro j ne
    exact ite_eq_right (fun v => ne (h.2 _ _ _ v hi))
  have no (i : B) : ¬ fits (C i) x := fun v => a ((h.1 _).mpr ⟨i,v⟩)
  simp [no,a]

end Mettapedia.Combinatorics.WitnessRigidity.CubePrice
