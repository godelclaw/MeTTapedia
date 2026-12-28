import MettapediaFourColor.LocalPortDiameterGrowth

/-!
# A bounded search for two simultaneous links
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

namespace Diameter
open Vertex
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k l : Fin 6}

namespace Growth

variable {X : Type} [Fintype X] {P : X → Prop} {A : Fin 3 → X → Prop} {f : Fin 3 → X → X}
  {x : X} {n : ℕ}

abbrev Front (A : Fin 3 → X → Prop) (f : Fin 3 → X → X) (x : X) (n : ℕ) :=
  {y // Trace A f x n y}

variable (m : ∀ i, Toggle P (A i) (f i)) (start : P x)
include m start

theorem doubles (left : ∀ q : Front A f x n, ¬Double A q.val)
    (right : ∀ q : Front A f x (n+1), ¬Double A q.val) :
    2 * Fintype.card (Front A f x n) ≤ Fintype.card (Front A f x (n+1)) := by
  choose c inj off using fun q => choices (left q)
  let send (p : Bool × Front A f x n) : Front A f x (n+1) :=
    ⟨_,p.2.property.next (c p.2 p.1) (off p.2 p.1)⟩
  have one : Function.Injective send := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    obtain ⟨e,g⟩ := recover m (stays m start u.property) (stays m start v.property)
      (off u a) (off v b) (right (send (a,u))) (congrArg Subtype.val h)
    have uv : u = v := Subtype.ext e
    subst v
    exact Prod.ext (inj u g) rfl
  simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_le_of_injective send one

theorem growth (miss : ∀ k ≤ n, ∀ q : Front A f x k, ¬Double A q.val) :
    2 ^ n ≤ Fintype.card (Front A f x n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Fintype.card_pos_iff.mpr ⟨⟨_,Trace.start⟩⟩
  | succ k ih =>
    rw [pow_succ']
    exact le_trans (Nat.mul_le_mul_left 2 (ih fun i h => miss i (by omega)))
      (doubles m start (miss k (by omega)) (miss (k+1) (le_refl _)))

theorem find_pair (h : Fintype.card X < 2 ^ n) :
    ∃ k ≤ n, ∃ y, Trace A f x k y ∧ P y ∧ Double A y := by
  by_contra! no
  have lower := growth (n := n) m start fun k le q =>
    no k le _ q.property (stays m start q.property)
  exact h.not_ge (lower.trans (Fintype.card_le_of_injective _
    (Subtype.val_injective : Function.Injective (@Subtype.val X (Trace A f x n)))))

end Growth

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
