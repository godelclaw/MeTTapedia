import Mettapedia.Combinatorics.WitnessRigidity.IsolationAnchor
import Mettapedia.Combinatorics.WitnessRigidity.ServiceChange

/-!
# Product isolation and column-specific changes of a single factor
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling Isolation
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} {n m : ℕ} {R : X → Y → Prop}
variable {F H : Z → Finset Y} {k : ℚ}

def successes (R : X → Y → Prop) (F : Z → Finset Y) (x : X) := Success (R x) F

theorem unique_product {I : Type*} (P : I → Y → Prop) :
    (∃! y : I → Y, ∀ i, P i (y i)) ↔ ∀ i, ∃! y, P i y := by
  constructor
  · rintro ⟨y,hy,hu⟩ i
    refine ⟨y i,hy i,fun z hz => ?_⟩
    have hh : Function.update y i z = y := by
      apply hu
      intro j
      by_cases he : j = i
      · simpa [he] using hz
      simpa [he] using hy j
    simpa using congrFun hh i
  intro hi
  choose y hy hu using fun i => show ∃ y, P i y ∧ ∀ z, P i z → z = y from hi i
  exact ⟨y,hy,fun z hz => funext fun i => hu i _ (hz i)⟩

def replaceBase (F H : Z → Finset Y) (G : Finset Z) (z : Z) :=
  if z ∈ G then H z else F z

theorem replace_success (he : successes R F ≤ successes R H) (G : Finset Z) :
    successes R (replaceBase F H G) = shared (successes R F) (successes R H) G := by
  funext x z
  change Success (R x) (replaceBase F H G) z = _
  unfold shared
  by_cases hz : z ∈ G
  · rw [show Success (R x) (replaceBase F H G) z = Success (R x) H z by
      simp only [Success,replaceBase,hz,↓reduceIte]]
    exact propext ⟨fun h => Or.inr ⟨hz,h⟩,fun h => h.elim (he x z) And.right⟩
  simp only [successes,Success,replaceBase,hz,↓reduceIte,false_and,or_false]

variable [Fintype Y]

def box (L : (Fin n → Z) → Fin n → Finset Y) (z : Fin n → Z) :=
  univ.filter (fun y : Fin n → Y => ∀ i, y i ∈ L z i)

def copies (n : ℕ) (F : Z → Finset Y) := box (fun (z : Fin n → Z) i => F (z i))

def editedList (F H : Z → Finset Y) (σ : Policy n Z) :=
  box (fun z i => if σ z = some i then H (z i) else F (z i))

theorem box_success (L : (Fin n → Z) → Fin n → Finset Y) (x : Fin n → X) (z : Fin n → Z) :
    successes (joint n R) (box L) x z ↔
      ∀ i, ∃! y, R (x i) y ∧ y ∈ L z i := by
  simp only [successes,Success,joint,box,mem_filter,mem_univ,true_and,← forall_and]
  exact unique_product (fun i y => R (x i) y ∧ y ∈ L z i)

theorem copies_success (n : ℕ) (R : X → Y → Prop) (F : Z → Finset Y) :
    successes (joint n R) (copies n F) = joint n (successes R F) := by
  funext x z
  exact propext (box_success _ x z)

theorem edited_success (he : successes R F ≤ successes R H) (σ : Policy n Z) :
    successes (joint n R) (editedList F H σ) = mixed (successes R F) (successes R H) σ := by
  funext x z
  apply propext
  rw [editedList,box_success]
  apply forall_congr'
  intro i
  by_cases hi : σ z = some i
  · simp only [hi,↓reduceIte,true_and]
    exact ⟨Or.inr,fun h => h.elim (he _ _) id⟩
  simp only [hi,↓reduceIte,false_and,or_false]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
