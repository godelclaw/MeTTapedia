import MettapediaFourColor.EulerianDartGeometry

/-!
# The native four-valent triangular star

The four spokes and their rim edges are read from the rotation itself.
A legal fold identifies two opposite, distinct, nonadjacent neighbours.
The remaining opposite neighbours may coincide. Minimum degree three
keeps the four rim edges distinct even in an embedded multigraph. Other
three-valent vertices need not be deleted before this operation.
-/

namespace FourColor.EulerianFourStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4)

omit geometry four in
def spoke (i : Fin 4) : R.D := (R.rho ^ i.val) d

omit geometry four in
def reverse (i : Fin 4) : R.D := R.alpha (spoke R d i)

omit geometry four in
def rim (i : Fin 4) : R.D := R.rho (reverse R d i)

omit geometry four in
def back (i : Fin 4) : R.D := R.alpha (rim R d i)

omit geometry four in
def neighbour (i : Fin 4) : V := R.vertOf (reverse R d i)

include geometry four

theorem period : R.rho (R.rho (R.rho (R.rho d))) = d := by
  have h := vertex_period R geometry d
  rw [four] at h
  simpa [pow_succ] using h

theorem rotate (i : Fin 4) : R.rho (spoke R d i) = spoke R d (i+1) := by
  have h := period R d geometry four
  fin_cases i <;> simp [spoke,pow_succ,h]

omit geometry four in
theorem spoke_source (i : Fin 4) : R.vertOf (spoke R d i) = R.vertOf d := by
  unfold spoke
  have all : ∀ n : ℕ, R.vertOf ((R.rho ^ n) d) = R.vertOf d := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Perm.mul_apply,R.vert_rho,ih]
  exact all i.val

theorem spoke_injective : Function.Injective (spoke R d) := by
  intro i j same
  have cycle := vertex_cycle R geometry (R.vertOf d)
  have member : d ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt]
  have eq := (cycle.pow_apply_eq_pow_apply member).mp same
  change i.val % degree R (R.vertOf d) = j.val % degree R (R.vertOf d) at eq
  rw [four,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at eq
  exact Fin.ext eq

theorem face_reverse (i : Fin 4) : R.phi (reverse R d i) = spoke R d (i+1) := by
  change R.rho (R.alpha (R.alpha (spoke R d i))) = _
  rw [R.alpha_involutive,rotate R d geometry four]

theorem face_rim (i : Fin 4) : R.phi (rim R d i) = reverse R d (i-1) := by
  have triangle := triangular R geometry (spoke R d i)
  have previous := face_reverse R d geometry four (i-1)
  have cancels : (i-1)+1 = i := by omega
  rw [cancels] at previous
  exact R.phi.injective (triangle.trans previous.symm)

theorem rotate_back (i : Fin 4) : R.rho (back R d i) = reverse R d (i-1) :=
  face_rim R d geometry four i

theorem back_source (i : Fin 4) : R.vertOf (back R d i) = neighbour R d (i-1) := by
  rw [← R.vert_rho (back R d i),rotate_back R d geometry four]
  rfl

omit geometry four in
theorem neighbour_away (i : Fin 4) : neighbour R d i ≠ R.vertOf d := by
  have h := (R.no_self_loops (spoke R d i)).symm
  simpa only [neighbour,reverse,spoke_source R d] using h

theorem consecutive_distinct (i : Fin 4) : neighbour R d i ≠ neighbour R d (i-1) := by
  have h := R.no_self_loops (rim R d i)
  change R.vertOf (R.rho (reverse R d i)) ≠ R.vertOf (back R d i) at h
  simpa only [R.vert_rho,back_source R d geometry four,neighbour] using h

omit four in
theorem no_two_return (minimum : ∀ v, 3 ≤ degree R v) (x : R.D) :
    R.rho (R.rho x) ≠ x := by
  intro returned
  have cyc := vertex_cycle R geometry (R.vertOf x)
  have divides := (cyc.pow_apply_eq (by simp [RotationSystem.dartsAt])).mp
    (show (R.rho ^ 2) x = x by simpa [pow_two] using returned)
  have bound := Nat.le_of_dvd (by decide : 0 < 2) divides
  have lower := minimum (R.vertOf x)
  change degree R (R.vertOf x) ≤ 2 at bound
  omega


theorem rim_injective : Function.Injective (rim R d) := by
  intro i j same
  exact spoke_injective R d geometry four (R.alpha.injective (R.rho.injective same))

theorem back_injective : Function.Injective (back R d) := by
  intro i j same
  exact rim_injective R d geometry four (R.alpha.injective same)

theorem spoke_ne_reverse (i j : Fin 4) : spoke R d i ≠ reverse R d j := by
  intro same
  have eq := congrArg R.vertOf same
  rw [spoke_source R d] at eq
  exact neighbour_away R d j eq.symm

theorem spoke_ne_rim (i j : Fin 4) : spoke R d i ≠ rim R d j := by
  intro same
  have eq := congrArg R.vertOf same
  change R.vertOf (spoke R d i) = R.vertOf (R.rho (reverse R d j)) at eq
  rw [spoke_source R d,R.vert_rho] at eq
  exact neighbour_away R d j eq.symm

theorem spoke_ne_back (i j : Fin 4) : spoke R d i ≠ back R d j := by
  intro same
  have eq := congrArg R.vertOf same
  rw [spoke_source R d,back_source R d geometry four] at eq
  exact neighbour_away R d (j-1) eq.symm

theorem reverse_ne_rim (i j : Fin 4) : reverse R d i ≠ rim R d j := by
  intro same
  have eq := congrArg R.alpha same
  change R.alpha (R.alpha (spoke R d i)) = back R d j at eq
  rw [R.alpha_involutive] at eq
  exact spoke_ne_back R d geometry four i j eq

theorem reverse_ne_back (i j : Fin 4) : reverse R d i ≠ back R d j := by
  intro same
  have eq := congrArg R.alpha same
  change R.alpha (R.alpha (spoke R d i)) = R.alpha (R.alpha (rim R d j)) at eq
  rw [R.alpha_involutive,R.alpha_involutive] at eq
  exact spoke_ne_rim R d geometry four i j eq

theorem rim_ne_back (minimum : ∀ v, 3 ≤ degree R v) (i j : Fin 4) :
    rim R d i ≠ back R d j := by
  have local_case (i : Fin 4) : rim R d i ≠ back R d (i+1) := by
    intro same
    apply no_two_return R geometry minimum (reverse R d i)
    change R.rho (rim R d i) = reverse R d i
    rw [same,rotate_back R d geometry four]
    congr 1
    omega
  have alternatives : i = j ∨ j = i+1 ∨ i = j+1 ∨ j = i+2 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases alternatives with rfl | rfl | rfl | rfl
  · exact (R.alpha_fixfree (rim R d i)).symm
  · exact local_case i
  · intro same
    apply local_case j
    have eq := congrArg R.alpha same
    simpa only [back,R.alpha_involutive] using eq.symm
  · intro same
    have eq := congrArg R.vertOf same
    change R.vertOf (R.rho (reverse R d i)) = R.vertOf (back R d (i+2)) at eq
    rw [R.vert_rho,back_source R d geometry four] at eq
    have arithmetic : (i+2)-1 = i+1 := by omega
    rw [arithmetic] at eq
    have distinct := consecutive_distinct R d geometry four (i+1)
    have cancel : (i+1)-1 = i := by omega
    rw [cancel] at distinct
    exact distinct eq.symm

/-- All sixteen local darts are distinct even if two opposite neighbours
coincide. The guard is a degree bound, not a simplicity assumption. -/
def chart (j : Fin 4 × Fin 4) : R.D :=
  (![spoke R d,reverse R d,rim R d,back R d] j.1) j.2

theorem chart_injective (minimum : ∀ v, 3 ≤ degree R v) :
    Function.Injective (chart R d) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ same
  have ss := spoke_injective R d geometry four
  have rr : Function.Injective (reverse R d) := R.alpha.injective.comp ss
  have ee := rim_injective R d geometry four
  have bb := back_injective R d geometry four
  have sr := spoke_ne_reverse R d geometry four
  have se := spoke_ne_rim R d geometry four
  have sb := spoke_ne_back R d geometry four
  have re := reverse_ne_rim R d geometry four
  have rb := reverse_ne_back R d geometry four
  have eb := rim_ne_back R d geometry four minimum
  fin_cases a <;> fin_cases b <;> change _ = _ at same
  all_goals dsimp [chart] at same
  all_goals first
    | exact Prod.ext rfl (ss same)
    | exact Prod.ext rfl (rr same)
    | exact Prod.ext rfl (ee same)
    | exact Prod.ext rfl (bb same)
    | exact False.elim (sr _ _ same)
    | exact False.elim (se _ _ same)
    | exact False.elim (sb _ _ same)
    | exact False.elim (re _ _ same)
    | exact False.elim (rb _ _ same)
    | exact False.elim (eb _ _ same)
    | exact False.elim (sr _ _ same.symm)
    | exact False.elim (se _ _ same.symm)
    | exact False.elim (sb _ _ same.symm)
    | exact False.elim (re _ _ same.symm)
    | exact False.elim (rb _ _ same.symm)
    | exact False.elim (eb _ _ same.symm)

end
end FourColor.EulerianFourStar
