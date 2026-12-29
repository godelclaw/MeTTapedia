import Mettapedia.Combinatorics.WitnessRigidity.ServiceGapRows
import Mettapedia.Combinatorics.WitnessRigidity.PackingIncidence

/-!
# A seven-dimensional rational certificate on twelve distinguished tiles
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
open Finset Service SpliceMasks ServiceChoice
open scoped Classical BigOperators

noncomputable section


def apart (u v : Tile) := ∃ i, (u i).1 = (v i).1 ∧ (u i).2 ≠ (v i).2

instance (u v : Tile) : Decidable (apart u v) := by unfold apart; infer_instance

abbrev Ray := Fin 13
abbrev Vec := Fin 7 → ℤ

/-- Zero represents every tile outside the distinguished set. -/
def representative : Ray → Tile :=
  ![![(false,1),(false,1),(false,1)],
    ![(true,1),(false,1),(false,1)],
    ![(false,1),(true,1),(false,1)],
    ![(false,1),(false,1),(true,1)],
    ![(true,0),(false,1),(false,1)],
    ![(false,1),(true,0),(false,1)],
    ![(false,1),(false,1),(true,0)],
    ![(true,2),(true,0),(false,1)],
    ![(true,2),(false,1),(true,0)],
    ![(true,0),(true,2),(false,1)],
    ![(false,1),(true,2),(true,0)],
    ![(true,0),(false,1),(true,2)],
    ![(false,1),(true,0),(true,2)]]

def rankOf (a : Entry) := a.2.val + (if a.1 then 3 else 0)

def index (u : Tile) : Ray :=
  match 36*rankOf (u 0) + 6*rankOf (u 1) + rankOf (u 2) with
  | 151 => 1
  | 61 => 2
  | 46 => 3
  | 115 => 4
  | 55 => 5
  | 45 => 6
  | 199 => 7
  | 189 => 8
  | 139 => 9
  | 69 => 10
  | 119 => 11
  | 59 => 12
  | _ => 0

theorem index_sound (u : Tile) (h : index u ≠ 0) : representative (index u) = u := by
  have he : ∀ a b c : Entry, index ![a,b,c] ≠ 0 →
      ∀ i, representative (index ![a,b,c]) i = ![a,b,c] i := by
    decide
  have hu : ![u 0,u 1,u 2] = u := by funext i; fin_cases i <;> rfl
  have hh := he (u 0) (u 1) (u 2)
  rw [hu] at hh
  exact funext (hh h)

def direction : Ray → Vec :=
  ![![0,0,0,0,0,0,0],
    ![-1,1,1,-1,1,1,2],
    ![1,-1,1,1,-1,1,2],
    ![1,1,-1,1,1,-1,2],
    ![0,2,2,4,0,0,0],
    ![2,0,2,0,4,0,0],
    ![2,2,0,0,0,4,0],
    ![3,0,0,0,3,0,0],
    ![3,0,0,0,0,3,0],
    ![0,3,0,3,0,0,0],
    ![0,3,0,0,0,3,0],
    ![0,0,3,3,0,0,0],
    ![0,0,3,0,3,0,0]]

def handle : Vec := ![3,3,3,3,3,3,2]

def ip (a b : Vec) :=
  a 0*b 0 + a 1*b 1 + a 2*b 2 + a 3*b 3 + a 4*b 4 + a 5*b 5 + 3*(a 6*b 6)

theorem ray_data : ip handle handle = 66 ∧
    (∀ i, ip (direction i) (direction i) = ip handle (direction i)) ∧
    (∀ i j, apart (representative i) (representative j) →
      ip (direction i) (direction j) = 0) := by
  decide

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
