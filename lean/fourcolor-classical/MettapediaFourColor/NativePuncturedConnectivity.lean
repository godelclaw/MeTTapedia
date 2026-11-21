import MettapediaFourColor.EulerianFourStarReconstruction

/-!
# Removing a vertex leaves a native triangular sphere connected

The actual cyclic neighbour walk reroutes every path that met the removed
vertex. Repeated neighbours and parallel edges are allowed. No colouring,
minimal-counterexample property or configuration certificate is used.
-/
namespace FourColor.NativePuncturedConnectivity
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D)

abbrev Kept := {v : V // v ≠ R.vertOf d}
abbrev graph : SimpleGraph (Kept R d) :=
  (rotationPrimalGraph R).induce {v | v ≠ R.vertOf d}
local notation "H" => graph R d

def ring (n : ℕ) : Kept R d :=
  ⟨R.vertOf (R.alpha ((R.rho ^ n) d)), fun same =>
    R.no_self_loops ((R.rho ^ n) d)
      ((EulerianDartDeletion.vertex_pow R n d).trans same.symm)⟩

def retract (v : V) : Kept R d :=
  if away : v ≠ R.vertOf d then ⟨v,away⟩ else ring R d 0

theorem retained (v : Kept R d) : retract R d v.val = v := by
  simp only [retract,dite_eq_left v.property]

theorem retract_value (v : V) (away : v ≠ R.vertOf d) :
    (retract R d v).val = v := by simp only [retract,dite_eq_left away]

theorem retract_hub : retract R d (R.vertOf d) = ring R d 0 := by simp [retract]

variable (geometry : Geometry R)

include geometry in
theorem around (n : ℕ) : (H).Reachable (ring R d 0) (ring R d n) := by
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    apply ih.trans
    apply SimpleGraph.Adj.reachable
    change (rotationPrimalGraph R).Adj (R.vertOf (R.alpha ((R.rho ^ n) d)))
      (R.vertOf (R.alpha ((R.rho ^ (n+1)) d)))
    simpa only [pow_succ',Perm.mul_apply] using
      EulerianFourStar.consecutive_neighbour_edge R geometry ((R.rho ^ n) d)

include geometry in
theorem from_hub (v : V) (adjacent : (rotationPrimalGraph R).Adj (R.vertOf d) v) :
    (H).Reachable (retract R d (R.vertOf d)) (retract R d v) := by
  have away : v ≠ R.vertOf d := adjacent.ne.symm
  obtain ⟨e,source,target⟩ := adjacent
  obtain ⟨n,same⟩ := (geometry.cyclic d e source.symm).exists_nat_pow_eq
  have last : ring R d n = retract R d v := by
    apply Subtype.ext
    rw [retract_value R d v away]
    change R.vertOf (R.alpha ((R.rho ^ n) d)) = v
    rw [same,target]
  rw [retract_hub,← last]
  exact around R d geometry n

include geometry in
theorem projected {u v : V} (adjacent : (rotationPrimalGraph R).Adj u v) :
    (H).Reachable (retract R d u) (retract R d v) := by
  by_cases first : u = R.vertOf d
  · subst u
    exact from_hub R d geometry v adjacent
  · by_cases second : v = R.vertOf d
    · subst v
      exact (from_hub R d geometry u adjacent.symm).symm
    · apply SimpleGraph.Adj.reachable
      change (rotationPrimalGraph R).Adj (retract R d u).val (retract R d v).val
      rwa [retract_value R d u first,retract_value R d v second]

include geometry in
theorem connected : (H).Connected := by
  let : Nonempty (Kept R d) := ⟨ring R d 0⟩
  constructor
  intro u v
  have route (a b : V) (reachable : (rotationPrimalGraph R).Reachable a b) :
      (H).Reachable (retract R d a) (retract R d b) := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp reachable
    clear reachable
    induction path with
    | refl => exact .rfl
    | tail _ edge ih => exact ih.trans (projected R d geometry edge)
  simpa only [retained] using route u.val v.val (geometry.connected u.val v.val)

omit d in
/-- The puncture is chosen geometrically, without a colouring input. -/
theorem supplied (v : V) (geometry : Geometry R) :
    ((rotationPrimalGraph R).induce {w | w ≠ v}).Connected := by
  obtain ⟨d,source⟩ := EulerianSphere.vertex_surjective R geometry v
  have result := connected R d geometry
  change ((rotationPrimalGraph R).induce {w | w ≠ R.vertOf d}).Connected at result
  rw [← source]
  exact result

end
end FourColor.NativePuncturedConnectivity
