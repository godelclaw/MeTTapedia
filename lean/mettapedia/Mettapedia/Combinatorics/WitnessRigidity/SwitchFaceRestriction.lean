import Mettapedia.Combinatorics.WitnessRigidity.SwitchFaceTwo

/-!
# Localizing a phase certificate to either face of a product
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

variable {Y V : Type*} [Preorder X] [Preorder Y] {H : X → W → Prop}
    {K : Y → V → Prop} {g : V → W} {f : Y → X} {n : ℕ}

def Face (H : X → W → Prop) (K : Y → V → Prop) (g : V → W) (f : Y → X) :=
  ∀ y w, H (f y) w → ∃ v, K y v ∧ w = g v

theorem Face.restrict (h : Face H K g f) (hg : Function.Injective g)
    (s : Schedule H n) {a : Y → ℕ} (ha : ∀ y, a y < n) (hm : Monotone a)
    (hh : ∀ x y, x ≤ y → a x = a y → s.pick (f x) = s.pick (f y)) :
    ∃ t : Schedule K n, t.level = a := by
  choose v hv he using fun y => h y _ (s.valid (f y))
  refine ⟨⟨v,a,hv,ha,hm,?_⟩,rfl⟩
  intro x y le eq
  apply hg
  rw [← he,← he y]
  exact hh x y le eq

theorem Face.up (h : Face H K g f) (hg : Function.Injective g)
    (s : Schedule H n) (hf : Monotone f) :
    ∃ t : Schedule K n, t.level = fun y => s.level (f y) :=
  h.restrict hg s (fun y => s.bound (f y)) (s.rise.comp hf)
    (fun _ _ le => s.agree (hf le))

theorem Face.down (h : Face H K g f) (hg : Function.Injective g)
    (s : Schedule H n) (hf : Antitone f) :
    ∃ t : Schedule K n, t.level = fun y => n - 1 - s.level (f y) := by
  refine h.restrict hg s ?_ ?_ ?_
  · intro y
    have hh := s.bound (f y)
    omega
  · intro x y le
    exact Nat.sub_le_sub_left (s.rise (hf le)) _
  · intro x y le he
    have hx := s.bound (f x)
    have hy := s.bound (f y)
    exact (s.agree (hf le) (by omega)).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
