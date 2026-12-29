import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutBudget
import Mettapedia.Combinatorics.WitnessRigidity.PrefixScheme

/-!
# A formula context at a cut, with the variables shared across it
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {R : Bits I → Bits Y → Prop} {F : K → Finset (Bits Y)}
variable {r n : ℕ}

def evalAt (a : Scheme Y I) (x : Bits I) (y : Bits Y) := a.eval (value x) y

def scope (a : Scheme Y I) := a.uses.toFinset

@[simp] theorem scope_neg (a : Scheme Y I) : scope (neg a) = scope a := by simp [scope]

@[simp] theorem scope_meet (a b : Scheme Y I) :
    scope (meet a b) = scope a ∪ scope b := by simp [scope]

@[simp] theorem scope_join (a b : Scheme Y I) :
    scope (join a b) = scope a ∪ scope b := by simp [scope]

def AgreeOn (B : Finset I) (x z : Bits I) := ∀ i ∈ B, x i = z i

theorem AgreeOn.sub (h : AgreeOn B x z) (hu : U ⊆ B) : AgreeOn U x z :=
  fun i hi => h i (hu hi)

theorem AgreeOn.eval (h : AgreeOn (scope a) x z) (y : Bits Y) :
    evalAt a x y = evalAt a z y := by
  induction a with
  | atom => rfl
  | bit c =>
    cases c with
    | inl => rfl
    | inr i => exact h i (by simp [scope])
  | neg a ih =>
    rw [scope_neg] at h
    exact congrArg Bool.not (ih h)
  | meet a b ih ig =>
    rw [scope_meet] at h
    exact congrArg₂ Bool.and (ih (h.sub subset_union_left)) (ig (h.sub subset_union_right))
  | join a b ih ig =>
    rw [scope_join] at h
    exact congrArg₂ Bool.or (ih (h.sub subset_union_left)) (ig (h.sub subset_union_right))

/-- Once the context agrees on B, the output depends only on the subtree bit. -/
def Tracks (R : Bits I → Bits Y → Prop) (a : Scheme Y I) (B : Finset I) :=
  ∀ x z, AgreeOn B x z → ∀ y, evalAt a x y = evalAt a z y → (R x y ↔ R z y)

theorem Tracks.both (h : Tracks R a B)
    (hu : (scope a ∩ B).card ≤ r) : Shared (scope a) R (2^r) 2 := by
  let g (x : Bits I) (i : ↥(scope a ∩ B)) := x i.val
  refine shared_of_finite g (evalAt a) ?_ (by simp) ?_
  · simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hu
  intro x z he y hy
  apply h
  · intro i hi
    by_cases ha : i ∈ scope a
    · rw [splice,ite_eq_left ha]
      exact congrFun he ⟨i,mem_inter.mpr ⟨ha,hi⟩⟩
    rw [splice,ite_eq_right ha]
  exact (AgreeOn.eval (a := a) (x := splice (scope a) x z) (z := x)
    (fun i hi => ite_eq_left hi) y).trans hy

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
