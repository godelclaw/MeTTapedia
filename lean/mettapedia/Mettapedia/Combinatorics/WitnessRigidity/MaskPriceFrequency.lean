import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceUniform

/-!
# Price of a fixed mask and a universal bound on the adaptive advantage
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
namespace TwoHalves
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {p : Word G → Bool} {ψ : Equiv.Perm G}
variable {x : Word G} {a b : NZ G}

def colors (ψ : Equiv.Perm G) (a : NZ G) (s : Finset (Site G)) :=
  univ.filter (fun g => pair a (mate ψ a g) = s)

theorem mem_colors (ψ : Equiv.Perm G) (a : NZ G) (s : Finset (Site G)) (g : G) :
    g ∈ colors ψ a s ↔ pair a (mate ψ a g) = s := by simp [colors]

def ceiling (p : Word G → Bool) (ψ : Equiv.Perm G) := 2 * (errors p (test ψ p)).card

theorem ceiling_eq (h : Binary G) (p : Word G → Bool) (ψ : Equiv.Perm G) :
    ceiling p ψ = 2 * (volume G * Fintype.card G) := by
  rw [ceiling,exception_count h]

theorem fixed_pay (h : Binary G) (hp : Alternates p) (ψ : Equiv.Perm G)
    (a : NZ G) (s : Finset (Site G)) :
    paid a (leave (test ψ p) s) = 2 * (volume G * (colors ψ a s).card) := by
  let w := fun g => if pair a (mate ψ a g) = s then (1 : ℕ) else 0
  have hw (x : Word G) (hx : x ∈ errors p (test ψ p)) :
      unitReward a (leave (test ψ p) s x) = w (left x) :=
    at_error h hp ((mem_error x).mp hx) a s
  rw [paid,savings hp (record_leave _ _) _ (unpaid a),← two_mul,
    sum_congr rfl hw,uniform h]
  simp [colors,w]

theorem two_colors (h : Binary G) (ψ : Equiv.Perm G) (a : NZ G) :
    2 ≤ (colors ψ a (pair a (mate ψ a 0))).card := by
  have he : ({0,a.val} : Finset G) ⊆ colors ψ a (pair a (mate ψ a 0)) := by
    intro g hg
    have hh := same h ψ a 0
    rw [zero_add] at hh
    rcases mem_insert.mp hg with rfl|hg
    · simp [colors]
    rw [mem_singleton.mp hg]
    simp [colors,hh]
  simpa [Ne.symm a.property] using card_le_card he

theorem upper_ratio (h : Binary G) (hp : Alternates p) (ψ : Equiv.Perm G) (a : NZ G)
    {Q : Word G → Finset (Site G)} (hq : Record (test ψ p) Q) :
    ∃ s, 2 * paid a Q ≤ Fintype.card G * paid a (leave (test ψ p) s) := by
  refine ⟨pair a (mate ψ a 0),?_⟩
  have hu := optimal hp ψ a hq
  rw [exception_count h] at hu
  rw [fixed_pay h hp]
  apply (Nat.mul_le_mul_left 2 hu).trans
  calc
    _ = Fintype.card G * (2 * (volume G * 2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (two_colors h ψ a)))

theorem plain (h : Binary G) (hp : Alternates p) (a : NZ G) :
    paid a (leave (test (Equiv.refl G) p) (pair a a)) =
      2 * (errors p (test (Equiv.refl G) p)).card := by
  have hh (g : G) : mate (Equiv.refl G) a g = a := by
    ext
    simp [mate]
  rw [fixed_pay h hp,exception_count h]
  simp [colors,hh]

end TwoHalves

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
