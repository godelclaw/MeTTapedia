import MettapediaFourColor.KempeCupSplice

/-!
# Lifting a component choice through erased caps

Closing a cap joins two former partners. A choice on that joined
component determines the choice at both erased ports. This construction
retains one coherent choice on every original component, including the
case in which the cap already closes an original component.

Successive caps are lifted in reverse attachment order. The laws hold
for arbitrary observation types and any finite history of distinct-port
caps; no matching or colouring strategy table is required.
-/

namespace FourColor.KempeCupLift

open KempeCupSplice

variable {α β : Type*} [DecidableEq α]

def lift (mate : α → α) (a b : α) (observation : α → β) (x : α) : β :=
  if x = a ∨ x = b then observation (mate a) else observation x

theorem lift_outside (mate : α → α) (a b : α) (observation : α → β) (x : α)
    (ha : x ≠ a) (hb : x ≠ b) :
    lift mate a b observation x = observation x := by
  simp [lift, ha, hb]

theorem lift_cap (mate : α → α) (a b : α) (observation : α → β) :
    lift mate a b observation a = observation (mate a) ∧
      lift mate a b observation b = observation (mate a) := by
  simp [lift]

/-- Changing the erased cap's choice preserves the shortened components. -/
theorem closed_lift (mate : α → α) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (a b : α) (hab : a ≠ b)
    (observation : α → β) (hclosed : Coherent (close mate a b) observation) :
    Coherent (close mate a b) (lift mate a b observation) := by
  intro x
  by_cases ha : x = a
  · subst x
    rw [cap_left mate hinv hfree a b hab]
    simp [lift]
  by_cases hb : x = b
  · subst x
    rw [cap_right mate hinv hfree a b hab]
    simp [lift]
  have hqa : close mate a b x ≠ a := by
    intro h
    have hh := congrArg (close mate a b) h
    rw [(involutive mate hinv a b) x, cap_left mate hinv hfree a b hab] at hh
    exact hb hh
  have hqb : close mate a b x ≠ b := by
    intro h
    have hh := congrArg (close mate a b) h
    rw [(involutive mate hinv a b) x, cap_right mate hinv hfree a b hab] at hh
    exact ha hh
  rw [lift_outside mate a b observation _ hqa hqb,
    lift_outside mate a b observation x ha hb]
  exact hclosed x

/-- The joined component's choice reconstructs coherent original choices. -/
theorem coherent_lift (mate : α → α) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (a b : α) (hab : a ≠ b)
    (observation : α → β) (hclosed : Coherent (close mate a b) observation) :
    Coherent mate (lift mate a b observation) := by
  apply ((coherent_iff mate hinv hfree a b hab _).mpr
    ⟨closed_lift mate hinv hfree a b hab observation hclosed, ?_⟩).1
  simp [lift]

def liftMany (mate : α → α) : List (α × α) → (α → β) → α → β
  | [], observation => observation
  | (a,b) :: caps, observation =>
      lift mate a b (liftMany (close mate a b) caps observation)

/-- Reverse lifting composes over any finite cap construction. -/
theorem coherent_liftMany (mate : α → α) (hinv : Function.Involutive mate)
    (hfree : ∀ x, mate x ≠ x) (caps : List (α × α))
    (distinct : ∀ cap ∈ caps, cap.1 ≠ cap.2) (observation : α → β)
    (hclosed : Coherent (closeMany mate caps) observation) :
    Coherent mate (liftMany mate caps observation) := by
  induction caps generalizing mate with
  | nil => exact hclosed
  | cons cap caps ih =>
    apply coherent_lift mate hinv hfree cap.1 cap.2
      (distinct cap (by simp))
    exact ih (close mate cap.1 cap.2) (involutive mate hinv _ _)
      (fixedPointFree mate hfree _ _)
      (fun c hc => distinct c (List.mem_cons_of_mem _ hc)) hclosed

theorem liftMany_outside (mate : α → α) (caps : List (α × α))
    (observation : α → β) (x : α)
    (outside : ∀ cap ∈ caps, x ≠ cap.1 ∧ x ≠ cap.2) :
    liftMany mate caps observation x = observation x := by
  induction caps generalizing mate with
  | nil => rfl
  | cons cap caps ih =>
    have hc := outside cap (by simp)
    rw [liftMany, lift_outside _ _ _ _ _ hc.1 hc.2]
    exact ih _ (fun c h => outside c (List.mem_cons_of_mem _ h))

def pairChoice (mate : α → α) (seed x : α) : Bool :=
  decide (x = seed ∨ x = mate seed)

theorem pairChoice_coherent (mate : α → α) (hinv : Function.Involutive mate)
    (seed : α) : Coherent mate (pairChoice mate seed) := by
  intro x
  have h₁ : mate x = seed ↔ x = mate seed := by
    constructor
    · intro h
      have hh := congrArg mate h
      rw [hinv x] at hh
      exact hh
    · intro h
      rw [h, hinv]
  have h₂ : mate x = mate seed ↔ x = seed := hinv.injective.eq_iff
  simp only [pairChoice, h₁, h₂, or_comm]

omit [DecidableEq α] in
theorem pair_excludes (mate : α → α) (hinv : Function.Involutive mate)
    (a b : α) (paired : mate a = b) (seed : α)
    (ha : seed ≠ a) (hb : seed ≠ b) : mate seed ≠ a ∧ mate seed ≠ b := by
  constructor
  · intro h
    have hh := congrArg mate h
    rw [hinv seed, paired] at hh
    exact hb hh
  · intro h
    apply ha
    apply hinv.injective
    exact h.trans paired.symm

/-- An already paired component disjoint from a new cap is retained. -/
theorem close_retains (mate : α → α) (hinv : Function.Involutive mate)
    (a b x y : α) (paired : mate x = y)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) :
    close mate a b x = y := by
  refine (unchanged mate hinv a b x hxa hxb ?_ ?_).trans paired
  · intro h
    apply hya
    rw [← paired, h, hinv a]
  · intro h
    apply hyb
    rw [← paired, h, hinv b]

end FourColor.KempeCupLift
