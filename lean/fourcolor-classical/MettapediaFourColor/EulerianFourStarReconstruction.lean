import MettapediaFourColor.EulerianFourStarGeometry
import MettapediaFourColor.EulerianStarColouring

/-!
# Complete colouring reconstruction through a four-valent fold

The first opposite pair is identified by the quotient. The old neighbour
cycle of that pair supplies an even path between the other two neighbours.
In every complete smaller three-colouring this path alternates between the
two colours different from its centre. Both opposite equalities therefore
hold in the same colouring, which reconstructs the entire original map.
-/

namespace FourColor.EulerianFourStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 3 ≤ degree R v)

include geometry four minimum

theorem first_neighbour_index (legal : LegalPair R d) (i : Fin 4)
    (same : neighbour R d i = neighbour R d 0) : i = 0 := by
  fin_cases i
  · rfl
  · exact False.elim (odd_neighbour_not_identified R d geometry four 1 (Or.inl rfl)
      (Or.inr (Or.inl same)))
  · exact False.elim (legal.distinct same.symm)
  · exact False.elim (odd_neighbour_not_identified R d geometry four 3 (Or.inr rfl)
      (Or.inr (Or.inl same)))

theorem first_hub_edge_unique (legal : LegalPair R d) (x : R.D)
    (source : R.vertOf x = neighbour R d 0) (target : R.vertOf (R.alpha x) = R.vertOf d) :
    x = reverse R d 0 := by
  obtain ⟨i,value⟩ := hub_dart R d geometry four (R.alpha x) target
  have other : neighbour R d i = neighbour R d 0 := by
    change R.vertOf (R.alpha (spoke R d i)) = _
    rw [value,R.alpha_involutive,source]
  have index := first_neighbour_index R d geometry four minimum legal i other
  subst i
  have flipped := congrArg R.alpha value
  rw [R.alpha_involutive] at flipped
  exact flipped.symm

omit minimum four in
/-- Consecutive neighbours around any native vertex share the third edge
of their actual triangular face, including in a multigraph. -/
theorem consecutive_neighbour_edge (x : R.D) :
    (rotationPrimalGraph R).Adj (R.vertOf (R.alpha x)) (R.vertOf (R.alpha (R.rho x))) := by
  have triangle := triangular R geometry (R.alpha x)
  change R.rho (R.alpha (R.rho (R.alpha (R.rho (R.alpha (R.alpha x)))))) = R.alpha x at triangle
  rw [R.alpha_involutive] at triangle
  have target := congrArg R.vertOf triangle
  rw [R.vert_rho] at target
  exact (show (rotationPrimalGraph R).Adj (R.vertOf (R.alpha (R.rho x)))
      (R.vertOf (R.alpha x)) from ⟨R.rho (R.alpha (R.rho x)),R.vert_rho _,target⟩).symm

omit geometry four minimum in
def neighbourPath (j : ℕ) : V := R.vertOf (R.alpha ((R.rho ^ (j+1)) (reverse R d 0)))

theorem path_start : neighbourPath R d 0 = neighbour R d 3 := by
  change R.vertOf (back R d 0) = _
  exact back_source R d geometry four 0

theorem path_finish (k : ℕ) (length : degree R (neighbour R d 0) = 2*k+2) :
    neighbourPath R d (2*k) = neighbour R d 1 := by
  have period := vertex_period R geometry (reverse R d 0)
  change (R.rho ^ degree R (neighbour R d 0)) (reverse R d 0) = reverse R d 0 at period
  rw [length] at period
  have end_dart : (R.rho ^ (2*k+1)) (reverse R d 0) = back R d 1 := by
    apply R.rho.injective
    have step := rotate_back R d geometry four 1
    change R.rho (back R d 1) = reverse R d 0 at step
    rw [step]
    simpa only [show 2*k+2 = (2*k+1)+1 by omega,pow_succ',Perm.mul_apply] using period
  unfold neighbourPath
  rw [end_dart]
  change R.vertOf (R.alpha (R.alpha (rim R d 1))) = _
  rw [R.alpha_involutive,rim,R.vert_rho]
  rfl

theorem path_away (legal : LegalPair R d) (k : ℕ)
    (length : degree R (neighbour R d 0) = 2*k+2) (j : ℕ) (bound : j ≤ 2*k) :
    neighbourPath R d j ≠ R.vertOf d := by
  intro target
  have source : R.vertOf ((R.rho ^ (j+1)) (reverse R d 0)) = neighbour R d 0 :=
    EulerianDartDeletion.vertex_pow R _ _
  have same := first_hub_edge_unique R d geometry four minimum legal _ source target
  have cycle := vertex_cycle R geometry (neighbour R d 0)
  have member : reverse R d 0 ∈ R.dartsAt (neighbour R d 0) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have divides := (cycle.pow_apply_eq member).mp same
  change degree R (neighbour R d 0) ∣ j+1 at divides
  have lower := Nat.le_of_dvd (by omega : 0 < j+1) divides
  omega

theorem path_spoke (legal : LegalPair R d) (k : ℕ)
    (length : degree R (neighbour R d 0) = 2*k+2) (j : ℕ) (bound : j ≤ 2*k) :
    (rotationPrimalGraph (reduced R d geometry four minimum legal)).Adj
      (vertexLabel R d legal (neighbourPath R d j)) (vertexLabel R d legal (neighbour R d 0)) := by
  apply edge_preserved_away R d geometry four minimum legal
    (path_away R d geometry four minimum legal k length j bound) (neighbour_away R d 0)
  exact (show (rotationPrimalGraph R).Adj (neighbour R d 0) (neighbourPath R d j) from
    ⟨(R.rho ^ (j+1)) (reverse R d 0),EulerianDartDeletion.vertex_pow R _ _,rfl⟩).symm

theorem path_step (legal : LegalPair R d) (k : ℕ)
    (length : degree R (neighbour R d 0) = 2*k+2) (j : ℕ) (bound : j < 2*k) :
    (rotationPrimalGraph (reduced R d geometry four minimum legal)).Adj
      (vertexLabel R d legal (neighbourPath R d j))
      (vertexLabel R d legal (neighbourPath R d (j+1))) := by
  apply edge_preserved_away R d geometry four minimum legal
    (path_away R d geometry four minimum legal k length j (by omega))
    (path_away R d geometry four minimum legal k length (j+1) (by omega))
  have edge := consecutive_neighbour_edge R geometry ((R.rho ^ (j+1)) (reverse R d 0))
  simpa only [neighbourPath,pow_succ',Perm.mul_apply] using edge

/-- The geometric even arc supplies the second opposite equality in every
whole smaller colouring. It is not an existential choice of boundary words. -/
theorem other_pair_equal (legal : LegalPair R d) (even : EvenDegrees R)
    (C : (rotationPrimalGraph (reduced R d geometry four minimum legal)).Coloring (Fin 3)) :
    C (vertexLabel R d legal (neighbour R d 1)) = C (vertexLabel R d legal (neighbour R d 3)) := by
  obtain ⟨n,hn⟩ := even (neighbour R d 0)
  have lower := minimum (neighbour R d 0)
  have length : degree R (neighbour R d 0) = 2*(n-1)+2 := by omega
  have parity := EulerianStarColouring.neighbour_arc_equal C
    (vertexLabel R d legal (neighbour R d 0)) (fun j => vertexLabel R d legal (neighbourPath R d j))
    (n-1) (path_spoke R d geometry four minimum legal (n-1) length)
    (path_step R d geometry four minimum legal (n-1) length)
  rw [path_start R d geometry four minimum,path_finish R d geometry four minimum (n-1) length] at parity
  exact parity.symm

theorem reconstruct (legal : LegalPair R d) (even : EvenDegrees R)
    (C : (rotationPrimalGraph (reduced R d geometry four minimum legal)).Coloring (Fin 3)) :
    ∃ D : (rotationPrimalGraph R).Coloring (Fin 3),
      ∀ v, v ≠ R.vertOf d → D v = C (vertexLabel R d legal v) := by
  apply EulerianStarColouring.restore_four (R.vertOf d)
    (neighbour R d 0) (neighbour R d 1) (neighbour R d 2) (neighbour R d 3)
    (fun v => C (vertexLabel R d legal v))
  · intro u v hu hv edge
    exact C.valid (edge_preserved_away R d geometry four minimum legal hu hv edge)
  · rintro v ⟨x,src,dst⟩
    obtain ⟨i,rfl⟩ := hub_dart R d geometry four x src
    have same : v = neighbour R d i := dst.symm
    fin_cases i
    · exact Or.inl same
    · exact Or.inr (Or.inl same)
    · exact Or.inr (Or.inr (Or.inl same))
    · exact Or.inr (Or.inr (Or.inr same))
  · apply congrArg C
    apply Subtype.ext
    exact (label_first R d).trans (label_third R d).symm
  · exact other_pair_equal R d geometry four minimum legal even C

/-- Native class preservation, strict actual dart descent and reconstruction
from every complete smaller colouring, with a purely geometric fold guard. -/
theorem degree_four_reduction (legal : LegalPair R d) (even : EvenDegrees R) :
    Geometry (reduced R d geometry four minimum legal) ∧
    EvenDegrees (reduced R d geometry four minimum legal) ∧
    Fintype.card (reduced R d geometry four minimum legal).D + 12 = Fintype.card R.D ∧
    (∀ C : (rotationPrimalGraph (reduced R d geometry four minimum legal)).Coloring (Fin 3),
      ∃ D : (rotationPrimalGraph R).Coloring (Fin 3),
        ∀ v, v ≠ R.vertOf d → D v = C (vertexLabel R d legal v)) :=
  ⟨sphere_reduced R d geometry four minimum legal,even_reduced R d geometry four minimum legal even,
    reduced_dart_count R d geometry four minimum legal,reconstruct R d geometry four minimum legal even⟩

end
end FourColor.EulerianFourStar
