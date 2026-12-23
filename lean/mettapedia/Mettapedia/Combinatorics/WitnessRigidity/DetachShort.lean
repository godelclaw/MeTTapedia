import Mettapedia.Combinatorics.WitnessRigidity.DetachCount

/-!
# Removing the frozen coordinates from the domain

The shortened map has the same output space and is still a quadratic
separator. A quiet coordinate contributes no interaction with the
others, so freezing all quiet coordinates cannot create new ones.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Detach
open scoped Classical Pointwise
open Module Cross Cross.Ternary SumFactor
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {i j : I}

abbrev Rest (S : Finset I) := {i : I // i ∉ S}

def pad (S : Finset I) : Word (Rest S) →ₗ[F] Word I where
  toFun x i := if h : i ∉ S then x ⟨i,h⟩ else 0
  map_add' x y := by funext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' t x := by funext i; by_cases h : i ∈ S <;> simp [h]

def cut (S : Finset I) (x : Word I) : Word (Rest S) := fun j => x j

variable {S : Finset I}

theorem pad_apply (x : Word (Rest S)) (i : Rest S) : pad S x i = x i := by
  simp [pad,i.property]

theorem pad_zero (x : Word (Rest S)) (e : i ∈ S) : pad S x i = 0 := by
  simp [pad,e]

theorem pad_legal (x : Word (Rest S)) : legal (pad S x) ↔ legal x := by
  constructor
  · intro a i
    simpa only [pad_apply] using a i
  intro a i
  by_cases h : i ∈ S
  · rw [pad_zero x h]
    decide
  rw [show pad S x i = x ⟨i,h⟩ from pad_apply x ⟨i,h⟩]
  exact a _

theorem short_sep (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (S : Finset I) :
    ∀ x, legal x → ∀ y, ¬legal y →
      eval d (L.comp (pad S)) (B.compl₁₂ (pad S) (pad S)) x ≠
      eval d (L.comp (pad S)) (B.compl₁₂ (pad S) (pad S)) y :=
  fun x a y b => sep _ ((pad_legal x).mpr a) _ (mt (pad_legal y).mp b)

theorem short_values (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (S : Finset I) :
    values d L B S = eval d (L.comp (pad S)) (B.compl₁₂ (pad S) (pad S)) '' {x | legal x} := by
  ext w
  constructor
  · rintro ⟨x,⟨h,e⟩,rfl⟩
    refine ⟨cut S x,fun i => h i,?_⟩
    have g : pad S (cut S x) = x := by
      funext i
      by_cases k : i ∈ S
      · exact (pad_zero _ k).trans (e i k).symm
      exact pad_apply (cut S x) ⟨i,k⟩
    exact congrArg (eval d L B) g
  rintro ⟨x,h,rfl⟩
  exact ⟨pad S x,⟨(pad_legal x).mpr h,fun _ e => pad_zero _ e⟩,rfl⟩

theorem size [Fintype I] (S : Finset I) :
    Fintype.card (Rest S) = Fintype.card I - S.card := by
  exact (Fintype.card_subtype_compl (· ∈ S)).trans (congrArg (Fintype.card I - ·) (Fintype.card_coe S))

end Mettapedia.Combinatorics.WitnessRigidity.Detach
