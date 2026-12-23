import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceCriterion

/-!
# Two independently colored halves of the input cube
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
namespace TwoHalves

abbrev NZ (G : Type*) [Zero G] := {g : G // g ≠ 0}
abbrev Site (G : Type*) [Zero G] := NZ G ⊕ NZ G
abbrev Word (G : Type*) [Zero G] := Site G → Bool

variable {G : Type*} [Fintype G] [AddCommGroup G]

def left (x : Word G) := Labels.color (Sum.elim (fun a : NZ G => a.val) (fun _ => 0)) x
def right (x : Word G) := Labels.color (Sum.elim (fun _ => 0) (fun a : NZ G => a.val)) x

def Binary (G : Type*) [AddCommGroup G] := ∀ a : G, a + a = 0

def test (ψ : Equiv.Perm G) (p : Word G → Bool) (x : Word G) :=
  if ψ (left x) = right x then !(p x) else p x

theorem error (ψ : Equiv.Perm G) (p : Word G → Bool) (x : Word G) :
    p x ≠ test ψ p x ↔ ψ (left x) = right x := by
  by_cases h : ψ (left x) = right x <;> cases hx : p x <;> simp [test,hx,h]

theorem hit (ψ : Equiv.Perm G) (p : Word G → Bool) (x : Word G) :
    p x = test ψ p x ↔ ψ (left x) ≠ right x :=
  by simpa only [ne_eq,not_not] using not_congr (error ψ p x)

theorem left_flip (h : Binary G) (x : Word G) (a : NZ G) :
    left (flip (.inl a) x) = left x + a.val ∧ right (flip (.inl a) x) = right x := by
  simp [left,right,Labels.shift h]

theorem right_flip (h : Binary G) (x : Word G) (a : NZ G) :
    left (flip (.inr a) x) = left x ∧ right (flip (.inr a) x) = right x + a.val := by
  simp [left,right,Labels.shift h]

omit [Fintype G] in
theorem different {u v : G} : u ≠ v → ∃ a : NZ G, u + a.val = v := by
  intro h
  exact ⟨⟨v-u,sub_ne_zero.mpr h.symm⟩,by simp⟩

omit [Fintype G] in
theorem move_ne (a : NZ G) (g : G) : g + a.val ≠ g :=
  fun h => a.property (add_left_cancel (h.trans (add_zero _).symm))

end TwoHalves

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
