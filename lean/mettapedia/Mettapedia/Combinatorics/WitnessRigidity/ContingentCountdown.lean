import Mettapedia.Combinatorics.WitnessRigidity.ContingentCover
import Mathlib.Combinatorics.Colex

/-!
# One transition system for every observation cover

The unfinished states are bits ordered from least to most significant.
Choosing the least active bit clears it and can set any lower bit.
If a smaller bit is active it may stay active or restore the chosen bit.

Compare the one-report NFA of Ryzhikov, *On shortest products for
nonnegative matrix mortality*, Theorem 4. Here a smaller bit only needs
two successors. Each successor can be reported in every compatible way.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open Finset
variable {I C : Type*} [LinearOrder I]

def falls (x a y : I) := (x ≠ a ∧ y = x) ∨ (x < a ∧ y = a) ∨ (x = a ∧ y < a)

/-- The report relation is the only parameter that changes between
observers. The action and the hidden transition are fixed. -/
def game (r : I → C → Prop) : System (Option I) I (Option C) Unit where
  accept x _ := x = none
  step
    | none, _, b, y => b = none ∧ y = none
    | some x, a, none, y => x = a ∧ y = none
    | some x, a, some c, some y => falls x a y ∧ r y c
    | some _, _, some _, none => False

def states (s : Finset I) := some '' (s : Set I)

omit [LinearOrder I] in
@[simp] theorem present {s : Finset I} {x : I} : some x ∈ states s ↔ x ∈ s := by
  simp [states]

theorem visible (f : I → C) : (game (reports f)).Visible (Option.map f) where
  reports := by
    rintro (_|x) a b y h
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    cases b with
    | none =>
      obtain ⟨_,rfl⟩ := h
      rfl
    | some c =>
      cases y with
      | none => exact h.elim
      | some z => exact congrArg some h.2
  checks := by
    rintro (_|x) (_|y) h w <;> simp_all [game]

variable {r : I → C → Prop}

theorem enabled (total : ∀ i, ∃ c, r i c) (x : Option I) (a : I) :
    (game r).enabled x a := by
  cases x with
  | none => exact ⟨none,none,rfl,rfl⟩
  | some x =>
    by_cases h : x = a
    · exact ⟨none,none,h,rfl⟩
    obtain ⟨c,hc⟩ := total x
    exact ⟨some c,some x,Or.inl ⟨h,rfl⟩,hc⟩

theorem done (r : I → C → Prop) (s : Set (Option I)) (a : I) :
    (game r).wins ((game r).post s a none) 0 := by
  refine ((game r).zero _).mpr ⟨(),?_⟩
  rintro y ⟨(_|x),_,h⟩ <;> exact h.2

theorem unfinished {s : Finset I} (ne : s.Nonempty) (r : I → C → Prop) :
    ¬ (game r).wins (states s) 0 := by
  rintro ok
  obtain ⟨x,hx⟩ := ne
  obtain ⟨w,hw⟩ := ((game r).zero _).mp ok
  have bad : some x = none := hw _ (present.mpr hx)
  cases bad

theorem reply {s : Finset I} {a y : I} {c : C} :
    some y ∈ (game r).post (states s) a (some c) ↔
      (∃ x ∈ s, falls x a y) ∧ r y c := by
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    exact ⟨⟨x,hx,h.1⟩,h.2⟩
  · rintro ⟨⟨x,hx,h⟩,hy⟩
    exact ⟨some x,present.mpr hx,h,hy⟩

theorem reply_includes {s t : Finset I} {a : I} (ht : together r t)
    (reach : ∀ y ∈ t, ∃ x ∈ s, falls x a y) :
    ∃ c, states t ⊆ (game r).post (states s) a (some c) := by
  obtain ⟨c,hc⟩ := ht
  refine ⟨c,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact reply.mpr ⟨reach _ hy,hc _ hy⟩

variable [Fintype I]

/-- Every unfinished posterior is a face, including when a single state
can send different reports on different visits. -/
theorem covered (r : I → C → Prop) (p : Set (Option I)) (a : I) (b : Option C) :
    (game r).covered r some ((game r).post p a b) := by
  classical
  cases b with
  | none => exact .inl (done ..)
  | some c =>
    let t := univ.filter (fun y => some y ∈ (game r).post p a (some c))
    have eq : (game r).post p a (some c) = states t := by
      ext y
      cases y with
      | some i => simp [t]
      | none =>
        have bad : none ∉ (game r).post p a (some c) := by
          rintro ⟨(_|x),_,h⟩
          · cases h.1
          · exact h
        simp [bad,states]
    by_cases h : t.Nonempty
    · refine .inr ⟨t,mem_faces.mpr ⟨h,c,?_⟩,eq⟩
      intro i hi
      obtain ⟨(_|x),_,hx⟩ := (mem_filter.mp hi).2
      · cases hx.1
      · exact hx.2
    · refine .inl (((game r).zero _).mpr ⟨(),?_⟩)
      rw [eq,not_nonempty_iff_eq_empty.mp h]
      simp [states]

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
