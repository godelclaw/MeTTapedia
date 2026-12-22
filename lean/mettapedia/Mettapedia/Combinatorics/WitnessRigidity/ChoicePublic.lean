import Mettapedia.Combinatorics.WitnessRigidity.ChoiceObserver

/-!
# Public identifications and a shared auxiliary label

A specification can require equality on some pairs while requiring
distinction on others. We compute the mandatory linear identifications,
then the exact alphabet needed to recover an arbitrary joint demand
from a public value and one unrestricted label. The demand can itself
be a function answering every future query.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Choice
open Submodule
variable {F V X Y Z : Type*} [Field F] [AddCommGroup V] [Module F V]

def required (F : Type*) [Field F] [Module F V] (φ : X → V) (E : X → X → Prop) :=
  span F (differences φ E)

theorem required_le {φ : X → V} {E : X → X → Prop} {K : Submodule F V} :
    required F φ E ≤ K ↔ ∀ x y, E x y → view K φ x = view K φ y := by
  rw [required,span_le]
  exact ⟨fun h x y e => view_eq.mpr (h ⟨x,y,e,rfl⟩),
    by rintro h _ ⟨x,y,e,rfl⟩; exact view_eq.mp (h x y e)⟩

theorem feasible (F : Type*) [Field F] [Module F V] (φ : X → V) (E R : X → X → Prop) :
    (∃ K : Submodule F V, (∀ x y, E x y → view K φ x = view K φ y) ∧
      distinguishes R (view K φ)) ↔ Safe (differences φ R) (required F φ E) := by
  simp only [← required_le,← quotient_test]
  exact ⟨fun ⟨_,l,h⟩ => down _ l h,fun h => ⟨_,le_rfl,h⟩⟩

omit [AddCommGroup V] [Module F V] in
theorem obstruction {φ : X → V} {R : X → X → Prop} {x y : X}
    (h : R x y) (e : φ x = φ y) (g : V → Z) : ¬ distinguishes R (g ∘ φ) :=
  fun t => t x y h (congrArg g e)

/-- Equal public and auxiliary labels determine the whole demand. -/
def recovers (f : X → Y) (d : X → Z) (r : ℕ) :=
  ∃ a : X → Fin r, ∀ x y, f x = f y → a x = a y → d x = d y

theorem degrade {W : Type*} {f : X → Y} {g : X → W} {d : X → Z} {r : ℕ}
    (h : ∀ x y, f x = f y → g x = g y) (t : recovers g d r) : recovers f d r :=
  let ⟨a,s⟩ := t
  ⟨a,fun x y e => s x y (h x y e)⟩

def answers (f : X → Y) (d : X → Z) (y : Y) := d '' {x | f x = y}

theorem advice [Finite X] (f : X → Y) (d : X → Z) (r : ℕ) :
    recovers f d r ↔ ∀ y, (answers f d y).ncard ≤ r := by
  classical
  constructor
  · rintro ⟨a,s⟩ y
    let P := {x | f x = y}
    have l := range_mono (f := fun x : P => a x) (g := fun x : P => d x)
      (fun x z => s x z (x.property.trans z.property.symm))
    rw [range_subtype] at l
    exact l.trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp))
  · intro l
    let _ := Fintype.ofFinite X
    have e (y : Y) : Nonempty (answers f d y ↪ Fin r) := by
      let _ : Fintype (answers f d y) := ((Set.toFinite {x | f x = y}).image d).fintype
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fin,Set.fintypeCard_eq_ncard]
      exact l y
    let c (y : Y) := (e y).some
    have m (x : X) (y : Y) (h : f x = y) : d x ∈ answers f d y := ⟨x,h,rfl⟩
    refine ⟨fun x => c (f x) ⟨d x,m x _ rfl⟩,fun x z h => ?_⟩
    have aux (y w : Y) (hx : f x = y) (hz : f z = w) (eq : y = w) :
        c y ⟨d x,m x y hx⟩ = c w ⟨d z,m z w hz⟩ → d x = d z := by
      cases eq
      intro t
      have q := (c y).injective t
      exact congrArg Subtype.val q
    exact aux _ _ rfl rfl h

theorem public_advice [Finite X] (F : Type*) [Field F] [Module F V] (φ : X → V)
    (E : X → X → Prop) (d : X → Z) (r : ℕ) :
    (∃ K : Submodule F V, (∀ x y, E x y → view K φ x = view K φ y) ∧
      recovers (view K φ) d r) ↔
    ∀ y, (answers (view (required F φ E) φ) d y).ncard ≤ r := by
  rw [← advice]
  constructor
  · rintro ⟨K,e,t⟩
    exact degrade (fun _ _ h => view_eq.mpr (required_le.mpr e (view_eq.mp h))) t
  · exact fun h => ⟨_,required_le.mp le_rfl,h⟩

end Mettapedia.Combinatorics.WitnessRigidity.Choice
