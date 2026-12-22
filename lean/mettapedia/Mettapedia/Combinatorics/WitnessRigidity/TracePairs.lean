import Mettapedia.Combinatorics.WitnessRigidity.TraceCounts

/-!
# Symmetry in the original coordinates of the ternary pair question
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trace
open scoped Classical
open Finset Module Locus


def original (I : Type*) : Word I ≃ₗ[F] (I → Letter) where
  toFun x i := (x (.inr i),x (.inl i) - x (.inr i))
  invFun x := Sum.elim (fun i => (x i).1 + (x i).2) (fun i => (x i).1)
  left_inv x := by funext i; cases i <;> simp
  right_inv x := by funext i; simp
  map_add' x y := by ext i <;> simp; ring
  map_smul' t x := by ext i <;> simp; ring

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
theorem letter_equiv (x : Word I) :
    accept x = if (∀ i, original I x i ≠ (1,2) ∧ original I x i ≠ (2,1)) then 1 else 0 := by
  rw [accept_iff]
  have e : ∀ t y : F, (t = 0 → y = 0) ↔
      (y,t-y) ≠ (1,2) ∧ (y,t-y) ≠ (2,1) := by decide
  congr 1
  exact propext (forall_congr' (fun i => e _ _))

theorem rigidity (b : Vec J) (L : (I → Letter) →ₗ[F] Vec J)
    (Q : Quad (I → Letter) (Vec J)) (small : Fintype.card J ≤ Fintype.card I)
    (s : ∀ x, (∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)) →
      ∀ y, ¬(∀ i, y i ≠ (1,2) ∧ y i ≠ (2,1)) → value b L Q x ≠ value b L Q y) :
    Fintype.card J = Fintype.card I ∧ L = 0 ∧ Function.Surjective (value b L Q) := by
  let e := (original I).toLinearMap
  let B : Quad (Word I) (Vec J) :=
    { toFun := fun x => (Q (e x)).comp e
      map_add' := by intro x y; ext z j; simp
      map_smul' := by intro t x; ext z j; simp }
  have sep : Separated (value b (L.comp e) B) := by
    intro x y eq
    rw [letter_equiv,letter_equiv]
    split <;> split
    · rfl
    next g a => exact False.elim (s _ g _ a eq)
    next a g => exact False.elim (s _ g _ a eq.symm)
    rfl
  refine ⟨minimum small sep,?_,fun y => ?_⟩
  · have z := homogeneous small sep
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩ := (original I).surjective x
    exact LinearMap.congr_fun z w
  obtain ⟨x,h⟩ := onto small sep y
  exact ⟨e x,h⟩

theorem pairs (m r : ℕ) (small : r ≤ m) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (b : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
      let P : V → Y := fun x => b + L x + B x x
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) →
        r = m ∧ L = 0 ∧ Function.Surjective P ∧ ∀ x, P (-x) = P x := by
  intro K V Y good b L B P h
  obtain ⟨e,l,u⟩ := rigidity b L B (by simpa) h
  refine ⟨by simpa using e,l,u,fun x => ?_⟩
  change value b L B (-x) = value b L B x
  rw [value,value,l,LinearMap.zero_apply,LinearMap.zero_apply,
    map_neg B,LinearMap.neg_apply,map_neg,neg_neg]

end Mettapedia.Combinatorics.WitnessRigidity.Trace
