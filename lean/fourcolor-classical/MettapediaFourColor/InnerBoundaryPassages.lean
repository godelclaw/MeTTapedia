import MettapediaFourColor.EulerianDartGeometry
import MettapediaFourColor.NativeSimpleCore

/-!
# Injectivity from reversed passages around bounded vertex stars

Two disjoint passages of two corners in a cyclic star of size at most six
must occupy opposite halves of a star of size six. On a boundary word this forces
any repeated label to reverse its neighbours. Such a repetition shrinks
to a loop or an immediate return, so a boundary without either is injective.
The geometric construction of the passages is a separate obligation.
-/
namespace FourColor.InnerBoundaryPassages

open Equiv Equiv.Perm

theorem opposite_of_separated {A : Type*}
    (r : Perm A) (s : Finset A) (cycle : r.IsCycleOn (s : Set A))
    (upper : s.card ≤ 6) (a b : A) (ha : a ∈ s) (hb : b ∈ s)
    (different : a ≠ b)
    (first : b ≠ r a) (second : b ≠ (r ^ 2) a)
    (backFirst : a ≠ r b) (backSecond : a ≠ (r ^ 2) b) :
    s.card = 6 ∧ (r ^ 3) a = b ∧ (r ^ 3) b = a := by
  obtain ⟨k, bound, last⟩ := cycle.exists_pow_eq ha hb
  have period := cycle.pow_card_apply ha
  have zero : k ≠ 0 := by
    intro h
    apply different
    simpa only [h, pow_zero, Perm.one_apply] using last
  have one : k ≠ 1 := by
    intro h
    apply first
    simpa only [h, pow_one] using last.symm
  have two : k ≠ 2 := by
    intro h
    exact second (h ▸ last.symm)
  have step : r b = (r ^ (k + 1)) a := by
    rw [pow_succ', Perm.mul_apply, last]
  have double : (r ^ 2) b = (r ^ (k + 2)) a := by
    rw [← last, ← Perm.mul_apply, ← pow_add]
    congr 2
    omega
  have notLast : k + 1 ≠ s.card := by
    intro h
    exact backFirst (step.trans (h ▸ period)).symm
  have notPenultimate : k + 2 ≠ s.card := by
    intro h
    exact backSecond (double.trans (h ▸ period)).symm
  have six : s.card = 6 := by omega
  have three : k = 3 := by omega
  refine ⟨six, three ▸ last, ?_⟩
  rw [← last, ← Perm.mul_apply, ← pow_add, three]
  simpa only [six] using period

theorem injective_of_reversed_repeats {A : Type*} {n : ℕ} (word : Fin n → A)
    (adjacent : ∀ i j, j.val = i.val + 1 → word i ≠ word j)
    (skip : ∀ i j, j.val = i.val + 2 → word i ≠ word j)
    (reverse : ∀ i j (gap : i.val + 2 < j.val), word i = word j →
      word ⟨i.val + 1, by omega⟩ = word ⟨j.val - 1, by omega⟩) :
    Function.Injective word := by
  have zero : ∀ k : ℕ, ∀ i j : Fin n, i.val + k = j.val →
      word i = word j → k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i j distance same
      by_cases empty : k = 0
      · exact empty
      by_cases one : k = 1
      · exact (adjacent i j (by omega) same).elim
      by_cases two : k = 2
      · exact (skip i j (by omega) same).elim
      have gap : i.val + 2 < j.val := by omega
      let left : Fin n := ⟨i.val + 1, by omega⟩
      let right : Fin n := ⟨j.val - 1, by omega⟩
      have inner := reverse i j gap same
      have next : left.val + (k - 2) = right.val := by dsimp [left, right]; omega
      have impossible := ih (k - 2) (by omega) left right next inner
      omega
  intro i j same
  rcases le_total i.val j.val with forward | backward
  · have h := zero (j.val - i.val) i j (by omega) same
    exact Fin.ext (by omega)
  · have h := zero (i.val - j.val) j i (by omega) same.symm
    exact Fin.ext (by omega)

end FourColor.InnerBoundaryPassages

namespace FourColor.NativeAnnulusPassages

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness
open Fin.NatCast Fin.CommRing
open EulerianSphere EulerianDartGeometry

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

/-- The four actual consecutive outgoing positions of each inner boundary
passage. Distinct boundary vertices are a conclusion, not an input. -/
structure Data (n : ℕ) where
  rim : Fin (n + 3) → V
  boundary : Fin (n + 3) → V
  passage : Fin (n + 3) → R.D
  rim_injective : Function.Injective rim
  outside : ∀ i j, boundary i ≠ rim j
  source : ∀ i, R.vertOf (passage i) = boundary i
  previous : ∀ i, R.vertOf (R.alpha (passage i)) = boundary (i - 1)
  first : ∀ i, R.vertOf (R.alpha (R.rho (passage i))) = rim i
  second : ∀ i, R.vertOf (R.alpha ((R.rho ^ 2) (passage i))) = rim (i + 1)
  next : ∀ i, R.vertOf (R.alpha ((R.rho ^ 3) (passage i))) = boundary (i + 1)

variable {n : ℕ} (F : Data R n) (geometry : Geometry R)
  (simple : NativeSimpleCore.Simple R)
  (lower : ∀ i, 5 ≤ degree R (F.boundary i))
  (upper : ∀ i, degree R (F.boundary i) ≤ 6)

omit geometry simple lower upper in
theorem boundary_edge (i : Fin (n + 3)) :
    (rotationPrimalGraph R).Adj (F.boundary i) (F.boundary (i + 1)) := by
  refine ⟨(R.rho ^ 3) (F.passage i), ?_, F.next i⟩
  have same : ∀ k : ℕ, R.vertOf ((R.rho ^ k) (F.passage i)) = F.boundary i := by
    intro k
    induction k with
    | zero => exact F.source i
    | succ k ih => rw [pow_succ', Perm.mul_apply, R.vert_rho, ih]
  exact same 3

include geometry simple lower upper in
theorem boundary_injective : Function.Injective F.boundary := by
  have oneVal : (1 : Fin (n + 3)).val = 1 := by simp
  have twoVal : (2 : Fin (n + 3)).val = 2 := by simp
  have atVertex (k : ℕ) (a : R.D) : R.vertOf ((R.rho ^ k) a) = R.vertOf a := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, R.vert_rho, ih]
  have adjacent (i : Fin (n + 3)) : F.boundary i ≠ F.boundary (i + 1) := by
    have different := R.no_self_loops ((R.rho ^ 3) (F.passage i))
    rwa [atVertex, F.source, F.next] at different
  have skip (i : Fin (n + 3)) : F.boundary i ≠ F.boundary (i + 2) := by
    intro same
    let a := F.passage (i + 1)
    have returned : (R.rho ^ 3) a = a := by
      apply simple
      · exact atVertex 3 a
      · dsimp [a]
        rw [F.next, F.previous, add_sub_cancel_right]
        have eq : i + 1 + 1 = i + 2 := by rw [add_assoc]; norm_num
        rw [eq]
        exact same.symm
    have cycle := vertex_cycle R geometry (R.vertOf a)
    have divides := (cycle.pow_apply_eq (by simp [RotationSystem.dartsAt])).mp returned
    have bound := Nat.le_of_dvd (by decide : 0 < 3) divides
    have small : degree R (R.vertOf a) ≤ 3 := bound
    have high := lower (i + 1)
    dsimp [a] at small
    rw [F.source] at small
    omega
  have reverse (i j : Fin (n + 3)) (different : i ≠ j)
      (same : F.boundary i = F.boundary j) :
      F.boundary (i + 1) = F.boundary (j - 1) := by
    let a := F.passage i
    let b := F.passage j
    have source : R.vertOf a = R.vertOf b := by dsimp [a, b]; rw [F.source, F.source, same]
    have cycle := vertex_cycle R geometry (R.vertOf a)
    have first : a ≠ b := by
      intro eq
      apply different
      apply F.rim_injective
      have h := congrArg (fun d => R.vertOf (R.alpha (R.rho d))) eq
      simpa only [a, b, F.first] using h
    have hba : b ≠ R.rho a := by
      intro eq
      have h := congrArg (fun d => R.vertOf (R.alpha d)) eq
      exact F.outside (j - 1) i (by simpa only [a, b, F.previous, F.first] using h)
    have hb2a : b ≠ (R.rho ^ 2) a := by
      intro eq
      have h := congrArg (fun d => R.vertOf (R.alpha d)) eq
      exact F.outside (j - 1) (i + 1) (by simpa only [a, b, F.previous, F.second] using h)
    have hab : a ≠ R.rho b := by
      intro eq
      have h := congrArg (fun d => R.vertOf (R.alpha d)) eq
      exact F.outside (i - 1) j (by simpa only [a, b, F.previous, F.first] using h)
    have ha2b : a ≠ (R.rho ^ 2) b := by
      intro eq
      have h := congrArg (fun d => R.vertOf (R.alpha d)) eq
      exact F.outside (i - 1) (j + 1) (by simpa only [a, b, F.previous, F.second] using h)
    have six : (R.dartsAt (R.vertOf a)).card ≤ 6 := by
      change degree R (R.vertOf a) ≤ 6
      simpa only [a, F.source] using upper i
    have opposite := InnerBoundaryPassages.opposite_of_separated R.rho
      (R.dartsAt (R.vertOf a)) cycle six a b
      (by simp [RotationSystem.dartsAt]) (by simp [RotationSystem.dartsAt, source])
      first hba hb2a hab ha2b
    have h := congrArg (fun d => R.vertOf (R.alpha d)) opposite.2.1
    simpa only [a, b, F.next, F.previous] using h
  apply InnerBoundaryPassages.injective_of_reversed_repeats
  · intro i j eq
    have index : j = i + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, oneVal]
      rw [Nat.mod_eq_of_lt (by have h := j.isLt; omega)]
      exact eq
    simpa only [index] using adjacent i
  · intro i j eq
    have index : j = i + 2 := by
      apply Fin.ext
      simp only [Fin.val_add, twoVal]
      rw [Nat.mod_eq_of_lt (by have h := j.isLt; omega)]
      exact eq
    simpa only [index] using skip i
  · intro i j gap same
    have different : i ≠ j := by intro eq; have h := congrArg Fin.val eq; omega
    have h := reverse i j different same
    have left : (⟨i.val + 1, by omega⟩ : Fin (n + 3)) = i + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, oneVal]
      rw [Nat.mod_eq_of_lt (by have h := j.isLt; omega)]
    have right : (⟨j.val - 1, by omega⟩ : Fin (n + 3)) = j - 1 := by
      apply Fin.ext
      change j.val - 1 = (j - 1).val
      rw [Fin.val_sub_one_of_ne_zero (by
        intro eq
        have h : j.val = 0 := congrArg Fin.val eq
        omega)]
    simpa only [left, right] using h

omit geometry simple lower upper in
def boundaryHom : SimpleGraph.cycleGraph (n + 3) →g rotationPrimalGraph R where
  toFun := F.boundary
  map_rel' := by
    intro i j edge
    have next : i = j + 1 ∨ j = i + 1 := by
      simpa only [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, add_comm] using edge
    rcases next with left | right
    · rw [left]
      exact (boundary_edge R F j).symm
    · rw [right]
      exact boundary_edge R F i

include geometry simple lower upper in
theorem boundaryHom_injective : Function.Injective (boundaryHom R F) :=
  boundary_injective R F geometry simple lower upper

end FourColor.NativeAnnulusPassages
