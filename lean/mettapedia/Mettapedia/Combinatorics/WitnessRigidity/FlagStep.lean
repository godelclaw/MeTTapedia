import Mettapedia.Combinatorics.WitnessRigidity.FlagVisible

/-!
# Compensating a collapsed reading by three values on a slice
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Flag
open Finset Module
open scoped Classical

open Peirce
variable {V Y Z : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  {S T K : Submodule F V} {f : V → Y} {g : V → Z}

def line (g : V → Z) (x d : V) := univ.image (fun a : F => g (x + a • d))

def Gain (g : V → Z) (d : V) : Prop :=
  (∀ x, 2 ≤ #(line g x d)) ∨
    ∃ b : V →ₗ[F] F, ∀ x, b x = 0 → 3 ≤ #(line g x d)

def Blind (K : Submodule F V) (f : V → Y) : Prop :=
  ∀ x d, d ∈ K → f (x+d) = f x

theorem lift {d x : V} (a : Blind K f) (p : d ∈ S)
    (q : d ∈ K) (j : x ∈ S) :
    #(line g x d) ≤ #(children (points S) f g (f x)) := by
  apply card_le_card
  intro z t
  obtain ⟨u,_,rfl⟩ := mem_image.mp t
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_points.mpr (S.add_mem j (S.smul_mem u p)),
    a _ _ (K.smul_mem u q)⟩,rfl⟩

theorem Refines.mono (h : Refines g f) (S : Submodule F V) :
    #((points S).image f) ≤ #((points S).image g) := by
  rw [← Nat.mul_one #((points S).image f)]
  exact h.uniform (fun x i => card_pos.mpr
    ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨i,rfl⟩)⟩)

theorem Wide.double (u : Wide K f) (a : Blind K f) (h : Refines g f)
    {d : V} (i : d ∈ S) (j : d ∈ K) (k : Gain g d) :
    2 ^ visible S K * 2 ≤ #((points S).image g) := by
  rcases k with t | ⟨b,t⟩
  · exact (Nat.mul_le_mul_right _ (u S)).trans (h.uniform
      (fun x p => (t x).trans (lift a i j (mem_points.mp p))))
  have m : points (S ⊓ b.ker) ⊆ points S :=
    fun _ p => mem_points.mpr (mem_points.mp p).1
  have v := h.bonus (b := 2) m (fun x p =>
    (t x (LinearMap.mem_ker.mp (mem_points.mp p).2)).trans (lift a i j (mem_points.mp p).1))
  have r := Nat.pow_le_pow_right (by decide : 0 < 2) (restrict S K b)
  rw [pow_succ] at r
  have s := u S
  have y := u (S ⊓ b.ker)
  omega

theorem Wide.step (u : Wide K f) (a : Blind K f) (h : Refines g f)
    (l : V →ₗ[F] F) (grow : ∀ d ∈ K, l d ≠ 0 → Gain g d) :
    Wide (K ⊓ l.ker) g := by
  intro S
  rcases le_or_gt (visible S (K ⊓ l.ker)) (visible S K) with w|w
  · exact (Nat.pow_le_pow_right (by decide) w).trans ((u S).trans (h.mono S))
  obtain ⟨d,i,j,k⟩ := direction w
  have z := Nat.pow_le_pow_right (by decide : 0 < 2) (reveal S K l)
  rw [pow_succ] at z
  exact z.trans (u.double a h i j (grow _ j k))

end Mettapedia.Combinatorics.WitnessRigidity.Flag
