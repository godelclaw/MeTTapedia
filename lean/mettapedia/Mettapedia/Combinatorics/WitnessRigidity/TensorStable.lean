import Mettapedia.Combinatorics.WitnessRigidity.TensorSlots

/-!
# Guaranteed capacity under arbitrary continuations and products
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Tensor
open Finset MvPolynomial
open scoped Classical
open Jet Mass

variable {n k : ℕ}

variable {Y Z : Type*} {f : Point n → Y} {g : Point k → Z} {a b : ℚ}

def Stable (f : Point n → Y) (a : ℚ) : Prop :=
  ∀ c, Bound f c → a ≤ c

theorem Supports.stable (h : Supports f a) : Stable f a := fun _ => duality h

theorem Stable.count (h : Stable f a) : a ≤ (#(univ.image f) : ℚ) :=
  h _ (Bound.count _)

theorem Stable.iff_slots :
    Stable f a ↔ ∀ c, Slots f c (Y × ℕ) → a ≤ c := by
  simp only [slots_iff,Stable]

theorem Stable.extend (h : Stable f a) (l : 0 ≤ a)
    {u : Point (n+k) → Z} (read : Z → Y)
    (old : ∀ x t, read (u (join x t)) = f x)
    (i : ∀ x, Stable (u ∘ join x) b) : Stable u (a*b) := by
  intro r v
  obtain ⟨x,p,q,c,d,e⟩ := v.factor read old
  exact (mul_le_mul_of_nonneg_left (i x _ d) l |>.trans (mul_le_mul_of_nonneg_right (h _ c) d.pos.le)).trans e

theorem Stable.cross (h : Stable f a) (l : 0 ≤ a) (v : Stable g b) :
    Stable (cross f g) (a*b) := by
  intro r t
  obtain ⟨p,q,c,d,e⟩ := Bound.iff_cross.mp t
  exact (mul_le_mul_of_nonneg_left (v _ d) l |>.trans (mul_le_mul_of_nonneg_right (h _ c) d.pos.le)).trans e

theorem exact_cross {c : ℚ} :
    Stable (cross f g) c ↔ ∀ a b, Bound f a → Bound g b → c ≤ a*b := by
  refine ⟨fun h a b x y => h _ (x.cross y),?_⟩
  intro h r u
  obtain ⟨p,q,x,y,e⟩ := Bound.iff_cross.mp u
  exact (h p q x y).trans e

theorem sharp {f : Point n → Y} (s : Stable f (2^n)) : 2^n ≤ #(univ.image f) := by
  exact_mod_cast s.count

theorem shared {f : Point n → Y} (s : Shared f) : Stable f (2^n) :=
  Supports.stable s

end Mettapedia.Combinatorics.WitnessRigidity.Tensor
