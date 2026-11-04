import MettapediaFourColor.EulerianDartGeometry

/-!
# Native pentagonal and hexagonal stars with distinct boundary vertices

The star and every rim edge are read from the original triangular rotation.
Distinct actual neighbours make the twenty or twenty-four local darts
injective. No colour, parity condition or exterior-size bound is used.
-/

namespace FourColor.FanHoleStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : ℕ} [NeZero n]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)

omit geometry arity allowed in
def spoke (i : Fin n) : R.D := (R.rho ^ i.val) d

omit geometry arity allowed in
def reverse (i : Fin n) : R.D := R.alpha (spoke R d i)

omit geometry arity allowed in
def rim (i : Fin n) : R.D := R.rho (reverse R d i)

omit geometry arity allowed in
def back (i : Fin n) : R.D := R.alpha (rim R d i)

omit geometry arity allowed in
def neighbour (i : Fin n) : V := R.vertOf (reverse R d i)

include geometry arity allowed

theorem period : (R.rho ^ n) d = d := by
  have h := vertex_period R geometry d
  rwa [arity] at h

theorem rotate (i : Fin n) : R.rho (spoke R d i) = spoke R d (i+1) := by
  have h := period R d geometry arity allowed
  rcases allowed with rfl | rfl <;>
    simp only [pow_succ,Perm.mul_apply,pow_zero,Perm.one_apply] at h <;>
    fin_cases i <;> simp [spoke,pow_succ,h]

omit geometry arity allowed in
theorem spoke_source (i : Fin n) : R.vertOf (spoke R d i) = R.vertOf d := by
  unfold spoke
  have all : ∀ n : ℕ, R.vertOf ((R.rho ^ n) d) = R.vertOf d := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Perm.mul_apply,R.vert_rho,ih]
  exact all i.val

theorem spoke_injective : Function.Injective (spoke (n := n) R d) := by
  intro i j same
  have cycle := vertex_cycle R geometry (R.vertOf d)
  have member : d ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt]
  have eq := (cycle.pow_apply_eq_pow_apply member).mp same
  change i.val % degree R (R.vertOf d) = j.val % degree R (R.vertOf d) at eq
  rw [arity,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at eq
  exact Fin.ext eq

theorem face_reverse (i : Fin n) : R.phi (reverse R d i) = spoke R d (i+1) := by
  change R.rho (R.alpha (R.alpha (spoke R d i))) = _
  rw [R.alpha_involutive,rotate R d geometry arity allowed]

theorem face_rim (i : Fin n) : R.phi (rim R d i) = reverse R d (i-1) := by
  have triangle := triangular R geometry (spoke R d i)
  have previous := face_reverse R d geometry arity allowed (i-1)
  have cancels : (i-1)+1 = i := sub_add_cancel i 1
  rw [cancels] at previous
  exact R.phi.injective (triangle.trans previous.symm)

theorem rotate_back (i : Fin n) : R.rho (back R d i) = reverse R d (i-1) :=
  face_rim R d geometry arity allowed i

theorem back_source (i : Fin n) : R.vertOf (back R d i) = neighbour R d (i-1) := by
  rw [← R.vert_rho (back R d i),rotate_back R d geometry arity allowed]
  rfl

omit geometry arity allowed in
theorem neighbour_away (i : Fin n) : neighbour R d i ≠ R.vertOf d := by
  have h := (R.no_self_loops (spoke R d i)).symm
  simpa only [neighbour,reverse,spoke_source R d] using h

theorem consecutive_distinct (i : Fin n) : neighbour R d i ≠ neighbour R d (i-1) := by
  have h := R.no_self_loops (rim R d i)
  change R.vertOf (R.rho (reverse R d i)) ≠ R.vertOf (back R d i) at h
  simpa only [R.vert_rho,back_source R d geometry arity allowed,neighbour] using h

theorem rim_injective : Function.Injective (rim (n := n) R d) := by
  intro i j same
  exact spoke_injective R d geometry arity allowed (R.alpha.injective (R.rho.injective same))

theorem back_injective : Function.Injective (back (n := n) R d) := by
  intro i j same
  exact rim_injective R d geometry arity allowed (R.alpha.injective same)

theorem spoke_ne_reverse (i j : Fin n) : spoke R d i ≠ reverse R d j := by
  intro same
  have eq := congrArg R.vertOf same
  rw [spoke_source R d] at eq
  exact neighbour_away R d j eq.symm

theorem spoke_ne_rim (i j : Fin n) : spoke R d i ≠ rim R d j := by
  intro same
  have eq := congrArg R.vertOf same
  change R.vertOf (spoke R d i) = R.vertOf (R.rho (reverse R d j)) at eq
  rw [spoke_source R d,R.vert_rho] at eq
  exact neighbour_away R d j eq.symm

theorem spoke_ne_back (i j : Fin n) : spoke R d i ≠ back R d j := by
  intro same
  have eq := congrArg R.vertOf same
  rw [spoke_source R d,back_source R d geometry arity allowed] at eq
  exact neighbour_away R d (j-1) eq.symm

theorem reverse_ne_rim (i j : Fin n) : reverse R d i ≠ rim R d j := by
  intro same
  have eq := congrArg R.alpha same
  change R.alpha (R.alpha (spoke R d i)) = back R d j at eq
  rw [R.alpha_involutive] at eq
  exact spoke_ne_back R d geometry arity allowed i j eq

theorem reverse_ne_back (i j : Fin n) : reverse R d i ≠ back R d j := by
  intro same
  have eq := congrArg R.alpha same
  change R.alpha (R.alpha (spoke R d i)) = R.alpha (R.alpha (rim R d j)) at eq
  rw [R.alpha_involutive,R.alpha_involutive] at eq
  exact spoke_ne_rim R d geometry arity allowed i j eq

theorem rim_ne_back (boundary : Function.Injective (neighbour (n := n) R d))
    (i j : Fin n) : rim R d i ≠ back R d j := by
  intro same
  have first := congrArg R.vertOf same
  change R.vertOf (R.rho (reverse R d i)) = R.vertOf (back R d j) at first
  rw [R.vert_rho,back_source R d geometry arity allowed] at first
  have second := congrArg (fun x => R.vertOf (R.alpha x)) same
  change R.vertOf (back R d i) = R.vertOf (R.alpha (R.alpha (rim R d j))) at second
  rw [R.alpha_involutive,back_source R d geometry arity allowed] at second
  change neighbour R d (i-1) = R.vertOf (R.rho (reverse R d j)) at second
  rw [R.vert_rho] at second
  have hi : i = j-1 := boundary first
  have hj : i-1 = j := boundary second
  rcases allowed with rfl | rfl
  all_goals
    have hiVal := congrArg Fin.val hi
    have hjVal := congrArg Fin.val hj
    simp only [Fin.val_sub, Fin.val_one] at hiVal hjVal
    omega


/-- The actual local chart retains distinct edges and oriented darts. -/
def chart (j : Fin 4 × Fin n) : R.D :=
  (![spoke R d,reverse R d,rim R d,back R d] j.1) j.2

theorem chart_injective (boundary : Function.Injective (neighbour (n := n) R d)) :
    Function.Injective (chart (n := n) R d) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ same
  have ss := spoke_injective R d geometry arity allowed
  have rr : Function.Injective (reverse (n := n) R d) := R.alpha.injective.comp ss
  have ee := rim_injective R d geometry arity allowed
  have bb := back_injective R d geometry arity allowed
  have sr := spoke_ne_reverse R d geometry arity allowed
  have se := spoke_ne_rim R d geometry arity allowed
  have sb := spoke_ne_back R d geometry arity allowed
  have re := reverse_ne_rim R d geometry arity allowed
  have rb := reverse_ne_back R d geometry arity allowed
  have eb := rim_ne_back R d geometry arity allowed boundary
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
end FourColor.FanHoleStar
