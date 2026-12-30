import Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneRegular

/-!
# The price of completing a partial transversal
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
open Finset Nibble Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}

variable {d s m q w u' : ℕ} {α β γ : ℝ}


variable {i j : Fin d} {x y : Pt s} {a b : Line s d}

def selected (η : ℝ) (s : ℕ) := ⌊(1-η)*s⌋₊

def budget (d : ℕ) (η : ℝ) (s : ℕ) :=
  selected η s + d*(s-selected η s)

theorem selected_le (hq : η ≤ 1) (s : ℕ) :
    (selected η s : ℝ) ≤ (1-η)*s := by
  have hh := sub_nonneg.mpr hq
  exact Nat.floor_le (by positivity)

theorem selected_lower (η : ℝ) (s : ℕ) :
    (1-η)*s-1 ≤ (selected η s : ℝ) := (Nat.sub_one_lt_floor _).le

theorem selected_cap (hp : 0 ≤ η) (hq : η ≤ 1) (s : ℕ) : selected η s ≤ s := by
  have he := (selected_le hq s).trans
    (mul_le_of_le_one_left (by positivity) (show 1-η ≤ 1 by linarith))
  exact_mod_cast he

theorem budget_cap (hd : 0 < d) (hs : d ≤ s) (hp : 0 ≤ η) (hq : η ≤ 1) :
    budget d η s ≤ s^2 := by
  have hh := selected_cap hp hq s
  apply le_trans _ (show d*s ≤ s^2 from by rw [sq]; exact Nat.mul_le_mul_right _ hs)
  unfold budget
  rw [Nat.mul_sub]
  have he := Nat.mul_le_mul_left d hh
  have hu := Nat.mul_le_mul_right (selected η s) (show 1 ≤ d from hd)
  rw [one_mul] at hu
  omega

theorem budget_le (d s : ℕ) (hp : 0 ≤ η) (hq : η ≤ 1) :
    (budget d η s : ℝ) ≤ s + d*(η*s+1) := by
  unfold budget
  push_cast [Nat.cast_sub (selected_cap hp hq s)]
  have he : (selected η s : ℝ) ≤ s := by exact_mod_cast selected_cap hp hq s
  exact add_le_add he (mul_le_mul_of_nonneg_left (by linarith [selected_lower η s])
    (by positivity))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
