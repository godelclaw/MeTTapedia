import MettapediaFourColor.TriangularStripFlux
import MettapediaFourColor.PeriodicTriangularStrip

/-!
# Equal rail phases do not make end profiles interchangeable

Two explicit five-vertex profiles have the same endpoint colours, but
different integer displacements. No triangular strip of length divisible
by three can join them while keeping the prescribed three-coloured rails.
The obstruction holds at every length; it is not a search timeout.
-/
namespace FourColor.TriangularStripPhaseObstruction
open TriangularColourFlux TriangularStripFlux
open scoped BigOperators

def periodicColour (x : ℕ) : Colour := ⟨x % 3, by omega⟩
def phaseHue (r : Hue) (x : ℕ) : Hue := ⟨(x+r.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem block_zero : ∀ r : Hue,
    delta (phaseHue r 0) (phaseHue r 1) 0 1 +
    delta (phaseHue r 1) (phaseHue r 2) 1 2 +
    delta (phaseHue r 2) (phaseHue r 3) 2 0 = 0 := by decide +kernel

theorem rail_zero (r : Hue) (n : ℕ) :
    along (phaseHue r) periodicColour (3*n) = 0 := by
  induction n with
  | zero => simp [along]
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [along, Finset.sum_range_add] at ih ⊢
    rw [ih,zero_add]
    have periodH (j : ℕ) : phaseHue r (3*n+j) = phaseHue r j := by
      apply Fin.ext
      simp [phaseHue,Nat.add_mod,Nat.mul_mod]
    have periodC (j : ℕ) : periodicColour (3*n+j) = periodicColour j := by
      apply Fin.ext
      simp [periodicColour,Nat.add_mod,Nat.mul_mod]
    simp only [show ∀ j, 3*n+j+1 = 3*n+(j+1) by omega,periodH,periodC]
    simpa [Finset.sum_range_succ,periodicColour,add_assoc] using block_zero r

def leftProfile : Fin 5 → Colour := ![0,2,1,3,0]
def rightProfile : Fin 5 → Colour := ![0,2,3,1,0]

def leftPattern : Fin 3 → Fin 5 → Colour :=
  ![![0,2,1,3,0],![1,3,0,2,1],![2,1,3,0,2]]
def rightPattern : Fin 3 → Fin 5 → Colour :=
  ![![0,2,3,1,0],![1,0,2,3,1],![2,3,1,0,2]]

theorem left_valid : PeriodicTriangularStrip.Valid leftPattern := by
  unfold PeriodicTriangularStrip.Valid
  decide +kernel
theorem right_valid : PeriodicTriangularStrip.Valid rightPattern := by
  unfold PeriodicTriangularStrip.Valid
  decide +kernel

/-- Each obstructing profile separately colours strips of every length.
The failure concerns their joint compatibility. -/
def leftColouring (length : ℕ) : TriangularStripFlux.Colouring length 4 :=
  PeriodicTriangularStrip.colouring leftPattern left_valid length

def rightColouring (length : ℕ) : TriangularStripFlux.Colouring length 4 :=
  PeriodicTriangularStrip.colouring rightPattern right_valid length

theorem different_displacements :
    along (hue 0) (fun y => leftProfile ⟨y%5,Nat.mod_lt _ (by decide)⟩) 4 ≠
    along (hue 0) (fun y => rightProfile ⟨y%5,Nat.mod_lt _ (by decide)⟩) 4 := by
  decide +kernel

/-- Complete rail data plus a shared left/right colouring would violate
the exact rectangle balance. -/
theorem no_join (n : ℕ) (C : TriangularStripFlux.Colouring (3*n) 4)
    (bottom : ∀ x ≤ 3*n, C.value x 0 = periodicColour x)
    (top : ∀ x ≤ 3*n, C.value x 4 = periodicColour x)
    (left : ∀ y : Fin 5, C.value 0 y.val = leftProfile y)
    (right : ∀ y : Fin 5, C.value (3*n) y.val = rightProfile y) : False := by
  have balance := rectangle C (3*n) le_rfl
  have rail_eq (y : ℕ) (boundary : ∀ x ≤ 3*n, C.value x y = periodicColour x) :
      rail C y (3*n) = 0 := by
    let r : Hue := ⟨(2*y)%3,Nat.mod_lt _ (by decide)⟩
    have same : rail C y (3*n) = along (phaseHue r) periodicColour (3*n) := by
      simp only [rail,along]
      apply Finset.sum_congr rfl
      intro x hx
      have hx' := Finset.mem_range.mp hx
      have hh (j : ℕ) : hue j y = phaseHue r j := by
        apply Fin.ext
        simp [hue,phaseHue,r,Nat.add_mod]
      rw [boundary x (by omega),boundary (x+1) (by omega),hh,hh]
    rw [same,rail_zero]
  rw [rail_eq 0 bottom,rail_eq 4 top,add_zero,zero_add] at balance
  apply different_displacements
  have first : column C 0 =
      along (hue 0) (fun y => leftProfile ⟨y%5,Nat.mod_lt _ (by decide)⟩) 4 := by
    simp only [column,along]
    apply Finset.sum_congr rfl
    intro y hy
    have small := Finset.mem_range.mp hy
    rw [left ⟨y,by omega⟩,left ⟨y+1,by omega⟩]
    simp [Nat.mod_eq_of_lt (show y < 5 by omega),Nat.mod_eq_of_lt (show y+1 < 5 by omega)]
  have last : column C (3*n) =
      along (hue 0) (fun y => rightProfile ⟨y%5,Nat.mod_lt _ (by decide)⟩) 4 := by
    simp only [column,along]
    apply Finset.sum_congr rfl
    intro y hy
    have small := Finset.mem_range.mp hy
    rw [right ⟨y,by omega⟩,right ⟨y+1,by omega⟩]
    have same (j : ℕ) : hue (3*n) j = hue 0 j := by
      apply Fin.ext
      simp [hue,Nat.add_mod,Nat.mul_mod]
    rw [same,same]
    simp [Nat.mod_eq_of_lt (show y < 5 by omega),Nat.mod_eq_of_lt (show y+1 < 5 by omega)]
  exact first.symm.trans (balance.trans last)

end FourColor.TriangularStripPhaseObstruction
