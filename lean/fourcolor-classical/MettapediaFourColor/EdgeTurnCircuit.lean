import MettapediaFourColor.EdgeTurnPrefix
import MettapediaFourColor.EdgeTurnLabels

/-!
# Testing actual cyclic stars in six states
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

open SphericalTurns EulerianDartGeometry

def atStep (d : R.D) (i : ℕ) := (R.rho ^ i) d

theorem next (d : R.D) (i : ℕ) : atStep R d (i + 1) = R.rho (atStep R d i) := by
  rw [atStep,atStep,pow_succ',Equiv.Perm.mul_apply]

theorem origin (d : R.D) (i : ℕ) : R.vertOf (atStep R d i) = R.vertOf d := by
  induction i with
  | zero => rfl
  | succ i ih => rw [next,R.vert_rho,ih]

def word (b : R.D → F2) (d : R.D) :=
  (List.range (degree R (R.vertOf d))).map (fun i => b (atStep R d i))

def Fits (b : R.D → F2) (v : V) :=
  ∃ p : R.D → F2, (∑ e ∈ R.dartsAt v, sign (p e)) = 0 ∧
    ∀ e, R.vertOf e = v → jumps R p e = b e

include geo
theorem emits (d e : R.D) (same : R.vertOf e = R.vertOf d) :
    ∃ i < degree R (R.vertOf d), atStep R d i = e :=
  (vertex_cycle R geo _).exists_pow_eq (by simp [RotationSystem.dartsAt])
    (by simp [RotationSystem.dartsAt,same])

theorem no_repeat (d : R.D) :
    Function.Injective (fun i : Fin (degree R (R.vertOf d)) => atStep R d i.val) := by
  intro i j e
  exact Fin.ext ((vertex_cycle R geo (R.vertOf d)).injOn_pow_apply
    (by simp [RotationSystem.dartsAt] : d ∈ R.dartsAt (R.vertOf d)) i.isLt j.isLt e)

theorem tally (d : R.D) (p : R.D → F2) :
    (∑ i ∈ range (degree R (R.vertOf d)), sign (p (atStep R d i))) =
      ∑ e ∈ R.dartsAt (R.vertOf d), sign (p e) := by
  refine sum_bij' (fun i _ => atStep R d i)
    (fun e he => (emits R geo d e (mem_filter.mp he).2).choose) ?_ ?_ ?_ ?_ ?_
  · intro i _
    simp [RotationSystem.dartsAt,origin]
  · intro e he
    exact mem_range.mpr (emits R geo d e (mem_filter.mp he).2).choose_spec.1
  · intro i hi
    let eq := emits R geo d (atStep R d i) (origin R d i)
    exact congrArg Fin.val (no_repeat R geo d (a₁ := ⟨eq.choose,eq.choose_spec.1⟩)
      (a₂ := ⟨i,mem_range.mp hi⟩) eq.choose_spec.2)
  · intro e he
    exact (emits R geo d e (mem_filter.mp he).2).choose_spec.2
  · intros; rfl

theorem test (b : R.D → F2) (d : R.D) :
    run (word R b d) = 0 ↔ Fits R b (R.vertOf d) := by
  let n := degree R (R.vertOf d)
  let f := fun i => b (atStep R d i)
  change initialRun f n = 0 ↔ _
  rw [closes]
  have ret : atStep R d n = d := vertex_period R geo d
  constructor
  · rintro ⟨p,h,back,z⟩
    let q := Function.extend (fun i : Fin n => atStep R d i.val)
      (fun i => p i.val) (fun _ => 0)
    have val (i : ℕ) (hi : i < n) : q (atStep R d i) = p i :=
      (no_repeat R geo d).extend_apply (fun j => p j.val) (fun _ => 0) ⟨i,hi⟩
    have vr (i : ℕ) (hi : i ≤ n) : q (atStep R d i) = p i := by
      rcases lt_or_eq_of_le hi with k|rfl
      · exact val _ k
      · rw [ret,back]
        exact val 0 (degree_positive R geo _)
    refine ⟨q,?_,?_⟩
    · rw [← tally R geo d]
      refine Eq.trans (sum_congr rfl ?_) z
      intro i hi
      rw [val _ (mem_range.mp hi)]
    · intro e he
      obtain ⟨i,hi,rfl⟩ := emits R geo d e he
      rw [jumps,← next,val i hi,vr (i + 1) hi]
      exact h i hi
  · rintro ⟨p,z,h⟩
    refine ⟨fun i => p (atStep R d i),?_,congrArg p ret,(tally R geo d p).trans z⟩
    intro i _
    simp only [next]
    exact h _ (origin R d i)

theorem passes (b : R.D → F2) : Local R b ↔
    (∀ d, b (R.alpha d) = b d) ∧ ∀ d, run (word R b d) = 0 := by
  constructor
  · intro h
    exact ⟨h.1,fun d => (test R geo b d).mpr (h.2 _)⟩
  rintro ⟨h,e⟩
  refine ⟨h,fun v => ?_⟩
  obtain ⟨d,hd⟩ := card_pos.mp (degree_positive R geo v)
  rw [← (mem_filter.mp hd).2]
  exact (test R geo b d).mp (e d)


end
end FourColor.EdgeTurn
