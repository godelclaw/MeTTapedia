import Mettapedia.Combinatorics.WitnessRigidity.TallyPairs
import Mettapedia.Combinatorics.WitnessRigidity.CrossVanish

/-!
# Reflection with both the first and second degree parts retained

In characteristic three, subtracting the first endpoint value from
the second gives exactly the derivative. The first value within a
fixed derivative class can still vary through the quadratic term.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Tally
open Finset Module Cross Cross.Ternary
variable {I Y T : Type*} [AddCommGroup Y] [Module F Y] [Fintype I] [Fintype T]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {c : Word I}

def colours (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) :=
  eval d L B '' {x | legal x}

omit [Fintype I] in
theorem difference (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c w : Word I) :
    eval d L B (c+w) + jacobian L B c w = eval d L B (c-w) := by
  rw [sub_eq_add_neg,Ternary.expand,Ternary.expand d L B c (-w)]
  simp only [map_neg,LinearMap.neg_apply,neg_neg]
  linear_combination (norm := abel) twice (jacobian L B c w)

theorem finite (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) :
    (colours d L B).Finite := (Set.toFinite _).image _

variable {X : T → Type*} {w : ∀ t, X t → Word I} {δ : T → Y}

def layer (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (w : ∀ t, X t → Word I) (t : T) :=
  Set.range fun u => eval d L B (c + w t u)

omit [Fintype I] [Fintype T] in
theorem inside (d : Y) (legalEnds : ∀ t u, legal (c+w t u) ∧ legal (c-w t u))
    (label : ∀ t u, jacobian L B c (w t u) = δ t) :
    ∀ t, ∀ y ∈ layer d L B c w t, y ∈ colours d L B ∧ y + δ t ∈ colours d L B := by
  rintro t _ ⟨u,rfl⟩
  have e := difference d L B c (w t u)
  rw [label] at e
  exact ⟨⟨_,(legalEnds t u).1,rfl⟩,⟨_,(legalEnds t u).2,e.symm⟩⟩

theorem layers (d : Y) (legalEnds : ∀ t u, legal (c+w t u) ∧ legal (c-w t u))
    (label : ∀ t u, jacobian L B c (w t u) = δ t) (inj : Function.Injective δ) :
    (∑ t, (layer d L B c w t).ncard) ≤ (colours d L B).ncard ^ 2 :=
  pairs (finite d L B) inj (inside d legalEnds label)

theorem strict (d : Y) (W : T → Word I)
    (ok : ∀ t, legal (c+W t) ∧ legal (c-W t))
    (inj : Function.Injective (fun t => jacobian L B c (W t)))
    (o : T) (z : W o = 0) :
    Fintype.card T + (colours d L B).ncard ≤ (colours d L B).ncard ^ 2 + 1 := by
  let v (t : T) (_ : Unit) := W t
  have e := inside (L := L) (B := B) (w := v) (δ := fun t => jacobian L B c (W t))
    d (fun t _ => ok t) (fun _ _ => rfl)
  have a : ∀ t, (layer d L B c v t).ncard = 1 := by
    intro t
    apply Set.ncard_eq_one.mpr
    exact ⟨eval d L B (c + W t),by simp [layer,v]⟩
  simpa only [a,sum_const,card_univ,smul_eq_mul,mul_one] using
    diagonal (finite d L B) inj e (o := o) (by simp [z])

end Mettapedia.Combinatorics.WitnessRigidity.Tally
