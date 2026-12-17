import Mettapedia.Combinatorics.WitnessRigidity.CornerMinor

/-!
# A seven-word ternary support at seven quarters

The indicator has exact degree five on seven inputs. Its support is
captured jointly by binary and ternary equations.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Seven



abbrev I := Fin 7

def A : Finset I := {0,1,2,3,4,5,6}
def B : Finset I := {4,5,6}
def C : Finset I := {2,3,6}
def D : Finset I := {1,2,3,4,5}
def E : Finset I := {0,2,3,4,5}
def G : Finset I := {0,1,3,5}
def H : Finset I := {0,1,2,4}

def points : Finset (Finset I) :=
  {A,B,C,D,E,G,H}

def table (x : Finset I) : F := if x ∈ points then 1 else 0

theorem indicator : Indicator table := by
  intro x; unfold table; split <;> simp

theorem weight_eq : weight table = 7 := by
  have he : (univ.filter fun x => table x ≠ 0) = points := by ext; simp [table]
  rw [weight,he]
  decide

private theorem cells (Y y : Finset I) :
    cell (twist table) Y y = points.filter (fun x => x ∩ Y = y) := by
  ext x
  simp [mem_cell,twist_ne,table]

private theorem marginal (Y : Finset I) :
    face (twist table) Y ∅ = ∑ x ∈ points with x ∩ Y = ∅, (-1:F)^x.card := by
  rw [face_eq_sum,cells]
  apply sum_congr rfl
  intro x hx
  simp [twist,table,(mem_filter.mp hx).1]

theorem order : Vanishes (twist table) 2 := by
  intro S hs
  rw [marginal]
  rcases Nat.eq_zero_or_pos S.card with h|h
  · rw [card_eq_zero.mp h]
    decide
  · obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    revert i
    decide

theorem degree : DegreeLE table 5 := by
  apply degree_iff.mpr
  rw [Fintype.card_fin]
  exact order

theorem tight : ∀ d < 5, ¬ DegreeLE table d := by
  exact degree.tight (m := 2) (by decide) (by rw [weight_eq]; decide) (by rw [weight_eq]; decide)


def accepts (x : Finset I) := x ∈ points

theorem accepts_iff (x : Finset I) : accepts x ↔ table x ≠ 0 := by
  simp [accepts,table]

def binary (x : Finset I) : ZMod 2 :=
  bit _ 0 x + bit _ 1 x + bit _ 4 x + bit _ 5 x + bit _ 6 x - 1

def left (x : Finset I) : F :=
  bit _ 2 x - bit _ 3 x - bit _ 4 x + bit _ 5 x

def right (x : Finset I) : F :=
  bit _ 0 x + bit _ 1 x + bit _ 3 x + bit _ 4 x - bit _ 6 x

theorem binary_linear : LinearForm binary :=
  (((((LinearForm.bit _ _).add (LinearForm.bit _ _)).add (LinearForm.bit _ _)).add
    (LinearForm.bit _ _)).add (LinearForm.bit _ _)).sub (LinearForm.const _)

theorem left_linear : LinearForm left :=
  (((LinearForm.bit _ _).sub (LinearForm.bit _ _)).sub (LinearForm.bit _ _)).add
    (LinearForm.bit _ _)

theorem right_linear : LinearForm right :=
  ((((LinearForm.bit _ _).add (LinearForm.bit _ _)).add (LinearForm.bit _ _)).add
    (LinearForm.bit _ _)).sub (LinearForm.bit _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem system : ∀ x : Finset I,
    x ∈ points ↔ binary x = 0 ∧ left x = 0 ∧ right x = 0 := by decide

/-- A missing Boolean point in the affine hull exists over every field.
Which point provides the obstruction depends on the characteristic. -/
theorem hole (K : Type*) [Field K] :
    ∃ x ∉ points, ∀ L : Finset I → K, LinearForm L →
      (∀ y ∈ points, L y = 0) → L x = 0 := by
  by_cases h : (2 : K) = 0
  · refine ⟨{0},by decide,fun L lin z => ?_⟩
    have eq : L B + L C + L E - L {0} = 2 * L {2,3,4,5,6} := by
      obtain ⟨a,b,r⟩ := lin
      simp [r,B,C,E]
      ring
    rw [z B (by decide),z C (by decide),z E (by decide),h] at eq
    simpa using eq
  refine ⟨∅,by decide,fun L lin z => ?_⟩
  have eq : 2 * L ∅ = L B + L C + L G + L H - 2 * L A := by
    obtain ⟨a,b,r⟩ := lin
    simp [r,A,B,C,G,H]
    ring
  rw [z B (by decide),z C (by decide),z G (by decide),z H (by decide),z A (by decide)] at eq
  simpa [h] using eq

theorem not_closed : ¬ Corner.Closed accepts := by
  obtain ⟨x,bad,good⟩ := hole F
  exact fun h => bad (h x good)

end Seven

end Mettapedia.Combinatorics.WitnessRigidity
