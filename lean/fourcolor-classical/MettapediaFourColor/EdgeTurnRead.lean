import MettapediaFourColor.EdgeTurnWitness

/-!
# Reading the edge bits back from any complete colouring
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geo : Geometry R)

open SphericalTurns GoertzelV24FaceDualConnectedness
open HeawoodAssembly (triangle name chart)

def index (c : Color) : K := if c = .c1 then 0 else if c = .c2 then 1 else 2

def sense (i j : K) : F2 := if j - i = 1 then 0 else 1

theorem read_three : ∀ a b c : Color, a ≠ b → b ≠ c → c ≠ a →
    let i := index (a+b)
    let j := index (b+c)
    let k := index (c+a)
    a+b = name i ∧ j-i = sign (sense i j) ∧ sense j k = sense i j := by decide +kernel

variable (C : (rotationPrimalGraph R).Coloring Color)

def edgeName (d : R.D) := index (C (R.vertOf d) + C (R.vertOf (R.alpha d)))

def senseAt (d : R.D) := sense (edgeName R C d) (edgeName R C (R.phi d))

theorem reverse_name (d : R.D) : edgeName R C (R.alpha d) = edgeName R C d := by
  simp only [edgeName,R.alpha_involutive,add_comm]

include geo

theorem read_triangle (d : R.D) :
    C (R.vertOf d) + C (R.vertOf (R.alpha d)) = name (edgeName R C d) ∧
    edgeName R C (R.phi d) - edgeName R C d = sign (senseAt R C d) ∧
    senseAt R C (R.phi d) = senseAt R C d := by
  have ne (e : R.D) : C (R.vertOf e) ≠ C (R.vertOf (R.phi e)) := by
    rw [target]
    exact C.valid ⟨e,rfl,rfl⟩
  have third := ne (R.phi (R.phi d))
  rw [EulerianDartGeometry.triangular R geo] at third
  unfold senseAt edgeName
  simp only [← target,EulerianDartGeometry.triangular R geo]
  exact read_three _ _ _ (ne d) (ne (R.phi d)) third

theorem read_closes : Closes R (senseAt R C) := by
  intro v
  have step (d) : sign (senseAt R C (R.rho d)) = edgeName R C (R.rho d) - edgeName R C d := by
    have e := (read_triangle R geo C (R.alpha d)).2.1
    rw [reverse_name,← (read_triangle R geo C (R.alpha d)).2.2] at e
    simpa only [RotationSystem.phi,Equiv.Perm.mul_apply,R.alpha_involutive] using e.symm
  have perm (f : R.D → K) : (∑ d ∈ R.dartsAt v, f (R.rho d)) = ∑ d ∈ R.dartsAt v, f d := by
    apply sum_equiv R.rho
    · simp [RotationSystem.dartsAt,R.vert_rho]
    · intros; rfl
  rw [← perm (fun d => sign (senseAt R C d))]
  simp only [step,sum_sub_distrib,perm,sub_self]

theorem read_bits {b} (h : Displays R C b) : Local R b := by
  have eq (d) : b d = senseAt R C d + senseAt R C (R.alpha d) := by
    have a := tips R geo C (senseAt R C) (fun d => (read_triangle R geo C d).2.2)
      (edgeName R C) (reverse_name R C) (fun d => (read_triangle R geo C d).1)
      (fun d => (read_triangle R geo C d).2.1) d
    exact (by decide : ∀ u v : F2, (u = 1 ↔ v = 1) → u = v) _ _ ((h d).trans a.symm)
  constructor
  · intro d
    rw [eq,eq,R.alpha_involutive,add_comm]
  intro v
  refine ⟨senseAt R C,read_closes R geo C v,fun d _ => ?_⟩
  have e := (read_triangle R geo C (R.alpha d)).2.2
  simp only [RotationSystem.phi,Equiv.Perm.mul_apply,R.alpha_involutive] at e
  rw [eq,jumps,e]

theorem local_iff (simple : Function.Injective R.endpoints) {b} :
    Local R b ↔ ∃ C : (rotationPrimalGraph R).Coloring Color, Displays R C b :=
  ⟨paint R geo simple,fun ⟨c,h⟩ => read_bits R geo c h⟩

end
end FourColor.EdgeTurn
