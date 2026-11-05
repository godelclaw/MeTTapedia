import MettapediaFourColor.TriangularFlipRim
import MettapediaFourColor.PolygonHoleFilling

/-!
# A hexagonal filling with a central triangle

Peel one ear and fan the remaining pentagon from the opposite rim vertex.
The three added diagonals form a triangle. Every rim vertex therefore
changes parity, unlike the two-position parity change of a hexagonal fan.
The construction uses the same native ear law as arbitrary polygons.
-/

namespace FourColor.HexagonTriangleFilling
open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip PolygonHole
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (arity : degree R (R.vertOf d) = 6) (simple : SimpleAt R (R.vertOf d))

abbrev oldSpoke (i : Fin 6) := FanHoleStar.spoke R d i
abbrev oldNeighbour (i : Fin 6) := FanHoleStar.neighbour R d i

def peeled := earMap R geometry d simple (by omega)

def order (i : Fin 5) : Fin 6 := ![3,4,5,1,2] i

include geometry arity simple

theorem distinct : Function.Injective (corner R d) :=
  supplied_corners R d geometry simple (by omega)

theorem old_injective : Function.Injective (oldSpoke R d) :=
  FanHoleStar.spoke_injective R d geometry arity (Or.inr rfl)

theorem retained_source (i : Fin 5) :
    (peeled R d geometry arity simple).vertOf (oldSpoke R d (order i)) = R.vertOf d := by
  apply (flipped_hub_fibre R d geometry (distinct R d geometry arity simple) _).mpr
  refine ⟨FanHoleStar.spoke_source R d _,?_⟩
  intro same
  have indices : order i = 0 := old_injective R d geometry arity simple same
  fin_cases i <;> norm_num [order,Fin.ext_iff] at indices

theorem retained_rotate (i : Fin 5) :
    (peeled R d geometry arity simple).rho (oldSpoke R d (order i)) =
      oldSpoke R d (order (i+1)) := by
  change (flipped R d geometry (distinct R d geometry arity simple)).rho _ = _
  rw [hub_rotation R d geometry (distinct R d geometry arity simple) _
    (FanHoleStar.spoke_source R d _) (by
      intro same
      have indices : order i = 0 := old_injective R d geometry arity simple same
      fin_cases i <;> norm_num [order,Fin.ext_iff] at indices)]
  rw [FanHoleStar.rotate R d geometry arity (Or.inr rfl)]
  change (if oldSpoke R d (order i + 1) = oldSpoke R d 0 then R.rho d
    else oldSpoke R d (order i + 1)) = oldSpoke R d (order (i+1))
  simp only [(old_injective R d geometry arity simple).eq_iff]
  fin_cases i
  · change (if (4 : Fin 6) = 0 then _ else oldSpoke R d 4) = oldSpoke R d 4
    exact ite_eq_right (by decide)
  · change (if (5 : Fin 6) = 0 then _ else oldSpoke R d 5) = oldSpoke R d 5
    exact ite_eq_right (by decide)
  · change (if (0 : Fin 6) = 0 then R.rho d else _) = oldSpoke R d 1
    rw [ite_eq_left rfl]
    rfl
  · change (if (2 : Fin 6) = 0 then _ else oldSpoke R d 2) = oldSpoke R d 2
    exact ite_eq_right (by decide)
  · change (if (3 : Fin 6) = 0 then _ else oldSpoke R d 3) = oldSpoke R d 3
    exact ite_eq_right (by decide)

def root : (peeled R d geometry arity simple).D := oldSpoke R d 3

theorem root_source : (peeled R d geometry arity simple).vertOf (root R d geometry arity simple) =
    R.vertOf d := retained_source R d geometry arity simple 0

theorem pentagon : degree (peeled R d geometry arity simple) (R.vertOf d) = 5 := by
  have h := flipped_hub_degree R d geometry (distinct R d geometry arity simple)
  change degree (peeled R d geometry arity simple) (R.vertOf d) + 1 = _ at h
  omega

def program : PolygonHole.Program R geometry (R.vertOf d) :=
  .ear d rfl simple (by omega)
    (.finish (root R d geometry arity simple) (root_source R d geometry arity simple)
      (pentagon R d geometry arity simple)
      (flipped_hub_simple R d geometry (distinct R d geometry arity simple) simple))

theorem pentagon_spoke (i : Fin 5) :
    FanHoleStar.spoke (peeled R d geometry arity simple) (root R d geometry arity simple) i =
      oldSpoke R d (order i) := by
  have h (i : Fin 5) := retained_rotate R d geometry arity simple i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [order] at h0 h1 h2 h3
  let q : Perm R.D := (peeled R d geometry arity simple).rho
  change (q ^ i.val) (oldSpoke R d 3) = oldSpoke R d (order i)
  change q (oldSpoke R d 3) = oldSpoke R d 4 at h0
  change q (oldSpoke R d 4) = oldSpoke R d 5 at h1
  change q (oldSpoke R d 5) = oldSpoke R d 1 at h2
  change q (oldSpoke R d 1) = oldSpoke R d 2 at h3
  fin_cases i <;> simp only [Fin.reduceFinMk,pow_succ',Perm.mul_apply,
    pow_zero,Perm.one_apply,h0,h1,h2,h3] <;> rfl


theorem pentagon_neighbour (i : Fin 5) :
    FanHoleStar.neighbour (peeled R d geometry arity simple)
      (root R d geometry arity simple) i = oldNeighbour R d (order i) := by
  change (peeled R d geometry arity simple).vertOf
    ((peeled R d geometry arity simple).alpha
      (FanHoleStar.spoke (peeled R d geometry arity simple)
        (root R d geometry arity simple) i)) = _
  rw [pentagon_spoke]
  apply hub_target R d geometry (distinct R d geometry arity simple)
    (oldSpoke R d (order i)) (FanHoleStar.spoke_source R d _)
  intro same
  have indices : order i = 0 := old_injective R d geometry arity simple same
  fin_cases i <;> norm_num [order,Fin.ext_iff] at indices

theorem corner_previous : corner R d 2 = oldNeighbour R d 5 := by
  have same : input R d 2 = oldSpoke R d 5 := by
    apply R.rho.injective
    rw [rho_input R d geometry, FanHoleStar.rotate R d geometry arity (Or.inr rfl)]
    rfl
  change R.vertOf (chart R d 2) = R.vertOf (R.alpha (oldSpoke R d 5))
  rw [← same]
  change R.vertOf (chart R d 2) = R.vertOf (R.alpha (R.alpha (chart R d 2)))
  rw [R.alpha_involutive]

theorem corner_next : corner R d 3 = oldNeighbour R d 1 := by
  have same : chart R d 4 = oldSpoke R d 1 := by
    change R.rho (R.alpha (R.alpha d)) = (R.rho ^ 1) d
    rw [R.alpha_involutive,pow_one]
  have h := chart_target R d geometry 4
  rw [same] at h
  exact h.symm

/-- All six boundary positions contribute once. No independent parity
marginal is substituted for the actual ear-and-fan geometry. -/
theorem contribution (x : V) (kept : x ≠ R.vertOf d) :
    (program R d geometry arity simple).contribution x =
      ∑ i : Fin 6, if oldNeighbour R d i = x then 1 else 0 := by
  change ((if corner R d 0 = x then 1 else 0) +
    (if corner R d 1 = x then 1 else 0) +
    (if corner R d 2 = x then 1 else 0) +
    (if corner R d 3 = x then 1 else 0) + 0) +
    FanHoleStar.parityContribution (n := 5) (peeled R d geometry arity simple)
      (root R d geometry arity simple) x = _
  rw [corner_previous R d geometry arity simple,corner_next R d geometry arity simple]
  have hub : corner R d 0 ≠ x := kept.symm
  have first : corner R d 1 = oldNeighbour R d 0 := rfl
  simp only [hub,ite_false,first,Nat.zero_add,Nat.add_zero,FanHoleStar.parityContribution,
    pentagon_neighbour R d geometry arity simple]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  norm_num [order,Fin.sum_univ_zero]
  let f (i : Fin 6) : ℕ := if oldNeighbour R d i = x then 1 else 0
  change f 0 + f 5 + f 1 + (f 4 + f 2 + f 3) =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))
  omega


theorem neighbour_iff (x : V) :
    (∃ i : Fin 6, oldNeighbour R d i = x) ↔
      (GoertzelV24FaceDualConnectedness.rotationPrimalGraph R).Adj (R.vertOf d) x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact FanHoleStar.neighbour_adjacent R d i
  · rintro ⟨a,source,target⟩
    obtain ⟨i,rfl⟩ := FanHoleStar.hub_dart R d geometry arity (Or.inr rfl) a source
    exact ⟨i,target⟩

theorem contribution_indicator (x : V) (kept : x ≠ R.vertOf d) :
    (program R d geometry arity simple).contribution x =
      if (GoertzelV24FaceDualConnectedness.rotationPrimalGraph R).Adj (R.vertOf d) x
        then 1 else 0 := by
  rw [contribution R d geometry arity simple x kept]
  have injective := fan_boundary R d geometry (Or.inr rfl) arity simple
  by_cases adjacent : (GoertzelV24FaceDualConnectedness.rotationPrimalGraph R).Adj (R.vertOf d) x
  · rw [ite_eq_left adjacent]
    obtain ⟨i,same⟩ := (neighbour_iff R d geometry arity simple x).mpr adjacent
    rw [Finset.sum_eq_single i]
    · rw [same]; exact ite_eq_left rfl
    · intro j _ different
      exact ite_eq_right (fun h => different (injective (h.trans same.symm)))
    · simp
  · rw [ite_eq_right adjacent]
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun h => adjacent ((neighbour_iff R d geometry arity simple x).mp ⟨i,h⟩))

end
end FourColor.HexagonTriangleFilling
