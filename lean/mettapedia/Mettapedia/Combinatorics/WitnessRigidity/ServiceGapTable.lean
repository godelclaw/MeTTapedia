import Mettapedia.Combinatorics.WitnessRigidity.ServiceCycle
import Mettapedia.Combinatorics.WitnessRigidity.SpliceFractionPower

/-!
# A crossed menu with a strict gap between integral and fractional covers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
open Finset Service SpliceMasks ServiceChoice
open scoped Classical BigOperators

noncomputable section


abbrev Entry := Bool × Symbol
abbrev Choice := Fin 3 → Bool
abbrev Tile := Fin 3 → Entry

def price : Entry → ℕ
  | (false,x) => ![1,5,6] x
  | (true,x) => ![2,3,7] x

def code (a : Entry) : ℕ := 4 ^ (a.2.val + if a.1 then 3 else 0)

def tag (a b c : Entry) := code a + code b + code c

def penalty (a b c : Entry) : ℕ :=
  match tag a b c with
  | 24 => 16
  | 36 => 49
  | 48 => 43
  | 1044 => 35
  | 516 => 15
  | 1056 => 56
  | 528 => 12
  | 2064 => 49
  | 2112 => 14
  | 768 => 27
  | _ => 0

def gain (a b c : Entry) := min (price a * price b * price c) 84

def allowance (a b c : Entry) := gain a b c + penalty a b c

def tile (c : Choice) (x : Word) (i : Fin 3) : Entry := (c i, x i)

def onTile (f : Entry → Entry → Entry → ℕ) (u : Tile) := f (u 0) (u 1) (u 2)

def scoreAt (f : Entry → Entry → Entry → ℕ) (c : Choice) (x : Word) : ℚ :=
  onTile f (tile c x)

def service := scoreAt gain
def upper := scoreAt allowance
def slack := scoreAt penalty

theorem upper_eq (c : Choice) (x : Word) : upper c x = service c x + slack c x := by
  simp [upper,service,slack,scoreAt,onTile,allowance]

theorem slack_nonneg (c : Choice) (x : Word) : 0 ≤ slack c x := Nat.cast_nonneg _

theorem service_nonneg (c : Choice) (x : Word) : 0 ≤ service c x := Nat.cast_nonneg _

theorem service_le (c : Choice) (x : Word) : service c x ≤ upper c x := by
  rw [upper_eq]
  exact le_add_of_nonneg_right (slack_nonneg _ _)

def marginals (f : Entry → ℕ) := f (false,0) + f (false,1) + f (false,2) =
  f (true,0) + f (true,1) + f (true,2)

theorem table_lines : ∀ a b : Entry,
    marginals (fun t => allowance t a b) ∧ marginals (fun t => allowance a t b) ∧
    marginals (fun t => allowance a b t) := by
  unfold marginals
  decide

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
