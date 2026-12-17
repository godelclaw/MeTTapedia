import Mettapedia.Combinatorics.WitnessRigidity.EnergyMoment

/-!
# A local bound for an arbitrary vector of quadratic forms
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [AddCommGroup X]
  [Module F X] [AddCommGroup Y] [Module F Y]

def weight (w : X → ℤ) (x : I → X) := ∏ i, w (x i)

def amp (w : X → ℤ) (d : X) (l : X →ₗ[F] F) :=
  (∑ a, w (a+d) * w (a-d) * tr (l a)) / 2

def Envelope (w B : X → ℤ) : Prop :=
  ∀ d (l : X →ₗ[F] F), |amp w d l| ≤ B d ∧
    ∀ c, (∑ a, w (a+d) * w (a-d) * tr (c + l a)) = amp w d l * tr c

variable {P : (I → X) → Y} {w B : X → ℤ}

def slope (h : Quadratic P) (f : Y →ₗ[F] F) (d : I → X) :=
  f ∘ₗ (-h.lin d)

theorem factor (h : Quadratic P) (e : Envelope w B) (f : Y →ₗ[F] F) (d : I → X) :
    phase P (weight w) f d =
      (∏ i, amp w (d i) (component (slope h f d) i)) * tr (f (P d - P (-d))) := by
  let L := slope h f d
  rw [← tensor (fun i a => w (a+d i) * w (a-d i)) (fun i => ⇑(component L i))
    (fun i => amp w (d i) (component L i)) (fun i => (e _ _).2)]
  unfold phase
  apply sum_congr rfl
  intro a _
  rw [difference h,map_add,← expand L,prod_mul_distrib]
  rfl

theorem amplitude (h : Quadratic P) (e : Envelope w B) (f : Y →ₗ[F] F) (d : I → X) :
    |phase P (weight w) f d| ≤ weight B d * 2 := by
  rw [factor h e,abs_mul,abs_prod]
  refine mul_le_mul ?_ (tr_abs _) (abs_nonneg _)
    (prod_nonneg fun _ _ => (abs_nonneg _).trans (e _ 0).1)
  unfold weight
  gcongr with i
  exact (e _ _).1

theorem majorize (h : Quadratic P) (e : Envelope w B) (f : Y →ₗ[F] F) (d : I → X) :
    phase P (weight w) f d ≤ weight B d * 2 :=
  (le_abs_self _).trans (amplitude h e f d)

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
