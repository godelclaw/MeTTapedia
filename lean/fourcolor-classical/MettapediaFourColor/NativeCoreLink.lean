import MettapediaFourColor.NativeSimpleCore
import MettapediaFourColor.EulerianFourStarReconstruction
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# The actual ordered link of a simple native vertex

The native rotation supplies one injective neighbour circuit, including
its closing edge. The circuit need not be induced: chords are retained.
Every neighbour occurs at exactly one coordinate of this actual link.
-/
namespace FourColor.NativeCoreLink
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D)
  (geometry : Geometry R) (simple : NativeSimpleCore.Simple R)
  {n : ℕ} (count : degree R (R.vertOf d) = n + 3)

def dart (_count : degree R (R.vertOf d) = n + 3) (i : Fin (n + 3)) : R.D :=
  (R.rho ^ i.val) d

def vertex (i : Fin (n + 3)) : V := R.vertOf (R.alpha (dart R d count i))

theorem source (i : Fin (n + 3)) : R.vertOf (dart R d count i) = R.vertOf d :=
  EulerianDartDeletion.vertex_pow R i.val d

theorem outside (i : Fin (n + 3)) : vertex R d count i ≠ R.vertOf d := by
  have distinct := (R.no_self_loops (dart R d count i)).symm
  rwa [source R d count i] at distinct

include geometry simple in
theorem injective : Function.Injective (vertex R d count) := by
  intro i j same
  have equal := simple (dart R d count i) (dart R d count j)
    ((source R d count i).trans (source R d count j).symm) same
  have member : d ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt]
  have powers := ((vertex_cycle R geometry (R.vertOf d)).pow_apply_eq_pow_apply member).mp equal
  change i.val % degree R (R.vertOf d) = j.val % degree R (R.vertOf d) at powers
  rw [count,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at powers
  exact Fin.ext powers

include geometry in
theorem after (i : Fin (n + 3)) : dart R d count (i + 1) = R.rho (dart R d count i) := by
  by_cases before : i.val + 1 < n + 3
  · have index : (i + 1).val = i.val+1 := by
      simp only [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
      exact Nat.mod_eq_of_lt before
    simp only [dart,index,pow_succ',Perm.mul_apply]
  · have last : i.val + 1 = n + 3 := by omega
    have wrap : i + 1 = 0 := by apply Fin.ext; simp [Fin.val_add,last]
    rw [wrap]
    change d = R.rho ((R.rho ^ i.val) d)
    rw [← Perm.mul_apply,← pow_succ',last,← count]
    exact (vertex_period R geometry d).symm

include geometry in
theorem adjacent (i : Fin (n + 3)) :
    (rotationPrimalGraph R).Adj (vertex R d count i) (vertex R d count (i + 1)) := by
  dsimp only [vertex]
  rw [after R d geometry count i]
  exact EulerianFourStar.consecutive_neighbour_edge R geometry (dart R d count i)

include geometry in
theorem complete (v : V) :
    (rotationPrimalGraph R).Adj (R.vertOf d) v ↔ ∃ i, vertex R d count i = v := by
  constructor
  · rintro ⟨e,atCore,atVertex⟩
    have initial : d ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt]
    have member : e ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt,atCore]
    obtain ⟨k,bound,equal⟩ := (vertex_cycle R geometry (R.vertOf d)).exists_pow_eq
      initial member
    change k < degree R (R.vertOf d) at bound
    rw [count] at bound
    refine ⟨⟨k,bound⟩,?_⟩
    change R.vertOf (R.alpha ((R.rho ^ k) d)) = v
    rw [equal,atVertex]
  · rintro ⟨i,rfl⟩
    exact ⟨dart R d count i,source R d count i,rfl⟩

include geometry in
def hom : cycleGraph (n + 3) →g rotationPrimalGraph R where
  toFun := vertex R d count
  map_rel' := by
    intro i j edge
    change i - j = 1 ∨ j - i = 1 at edge
    rcases edge with first | second
    · have same : i = j + 1 := by simpa only [add_comm] using sub_eq_iff_eq_add.mp first
      rw [same]
      exact (adjacent R d geometry count j).symm
    · have same : j = i + 1 := by simpa only [add_comm] using sub_eq_iff_eq_add.mp second
      rw [same]
      exact adjacent R d geometry count i

include geometry in
def walk : (rotationPrimalGraph R).Walk
    (vertex R d count 0) (vertex R d count 0) :=
  (cycleGraph.cycle n).map (hom R d geometry count)

include geometry simple in
theorem isCycle : (walk R d geometry count).IsCycle :=
  (cycleGraph.isCycle_cycle).map (injective R d geometry simple count)

include geometry in
theorem length : (walk R d geometry count).length = n + 3 := by
  simp only [walk,Walk.length_map,cycleGraph.length_cycle]

end
end FourColor.NativeCoreLink
