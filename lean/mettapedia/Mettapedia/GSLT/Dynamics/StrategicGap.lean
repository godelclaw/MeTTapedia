import Mettapedia.GSLT.Dynamics.StrategicHidden

/-!
# Exact criterion for charging the identical hidden edge

For the one-action star a potential on identical edges is complete for
all prices exactly when the terminal label determines the outcome.
One collision permits arbitrarily large overestimates.
-/

namespace Mettapedia.GSLT.Dynamics.StrategicObservation

open Mettapedia.GSLT.Ultrainfinite Mettapedia.GSLT.IndexedOperational
open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Policy ExecutionPathObservation

namespace Hidden
open Potential

variable {D B : Type} {k : ℕ}

def payable (label : D → B) (f g : D → ℕ) (k : ℕ) :=
  ∃ v, valid (root D) (rate (billOf label f)) (rate (billOf label g)) k v

theorem payable_iff (label : D → B) (f g : D → ℕ) :
    payable label f g k ↔ ∀ i, g i ≤ k + f i := by
  constructor
  · rintro ⟨v,start,pay⟩ i
    have le : g i + v (leaf i) ≤ v (root D) + f i :=
      pay (x := root D) (y := leaf i) ⟨.refl _⟩ ⟨rfl,rfl⟩
    omega
  · intro all
    let v : (graph D).Term → ℕ := fun x => if Sum.isLeft (x : Unit ⊕ D) then k else 0
    refine ⟨v,le_rfl,?_⟩
    intro x y _ step
    change Unit ⊕ D at x y
    rcases x with _|i
    · rcases y with _|j
      · cases (show false = true from step.2)
      change g j + 0 ≤ k + f j
      simpa using all j
    cases (show false = true from step.1)

theorem gap {label : D → B} {i j : D} (ne : i ≠ j) (eq : label i = label j) (d : ℕ) :
    ∃ f g : D → ℕ,
      permits (billOf label f) (billOf label g) (root D) 0 ∧
      ∀ k, payable label f g k ↔ d ≤ k := by
  classical
  let f (x : D) := if x = i then 0 else d
  let g (_ : D) := d
  refine ⟨f,g,(price_iff ..).mpr ?_,fun k => ?_⟩
  · intro x
    by_cases h : x = i
    · subst x
      exact ⟨j,eq,by simp [g,f,ne.symm]⟩
    exact ⟨x,rfl,by simp [g,f,h]⟩
  rw [payable_iff]
  exact ⟨fun all => by simpa [f,g] using all i,
    fun le x => le.trans (Nat.le_add_right ..)⟩

theorem complete_iff (label : D → B) :
    (∀ (f g : D → ℕ) k, permits (billOf label f) (billOf label g) (root D) k →
      payable label f g k) ↔ Function.Injective label := by
  constructor
  · intro all i j eq
    by_contra ne
    obtain ⟨f,g,ok,sharp⟩ := gap ne eq 1
    exact Nat.not_succ_le_zero _ ((sharp 0).mp (all f g 0 ok))
  intro inj f g k ok
  apply (payable_iff ..).mpr
  intro i
  obtain ⟨j,e,le⟩ := (price_iff ..).mp ok i
  rwa [← inj e] at le

end Hidden
end Mettapedia.GSLT.Dynamics.StrategicObservation
