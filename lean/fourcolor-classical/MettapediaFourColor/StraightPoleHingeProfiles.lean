import MettapediaFourColor.StraightPoleHingeGap

/-!
# The possible runs on a seven

At a pentagon a pair end costs three and a triple middle costs
four. A singleton costs at most four, or just two opposite a run.
A gap sends one for a single arm and at least two for two arms
or a triple. There are four crowded arrangements, up to rotation,
after ruling out four consecutive pentagons.
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t : W}

def limit (b : Fin 7 → Bool) : ℤ :=
  if b 0 then
    if b 6 then (if b 1 then 4 else 3)
    else if b 1 then 3
    else if (b 2 && b 3 || b 5 && b 4) then 2 else 4
  else if (b 6 && b 1) then
    if (b 5 && b 2 || b 5 && b 4 || b 2 && b 3) then -2
    else if (b 5 || b 2) then -1 else 3
  else 0

def ceiling (b : Fin 7 → Bool) :=
  ∑ j : Fin 7, limit (fun i => b (i + j))

def crowded (b : Fin 7 → Bool) : Prop :=
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false ∧
    b 4 = true ∧ b 5 = true ∧ b 6 = false) ∨
  (b 0 = false ∧ b 1 = true ∧ b 2 = false ∧ b 3 = true ∧
    b 4 = true ∧ b 5 = false ∧ b 6 = true) ∨
  (b 0 = false ∧ b 1 = true ∧ b 2 = false ∧ b 3 = false ∧
    b 4 = true ∧ b 5 = false ∧ b 6 = true) ∨
  (b 0 = false ∧ b 1 = true ∧ b 2 = false ∧ b 3 = false ∧
    b 4 = false ∧ b 5 = false ∧ b 6 = true)

instance (b : Fin 7 → Bool) : Decidable (crowded b) := by
  unfold crowded
  infer_instance

theorem profiles (b : Fin 7 → Bool) (large : 10 < ceiling b) :
    ∃ j, crowded (fun i => b (i + j)) := by
  have check : ∀ a b c d e f g : Bool, 10 < ceiling ![a, b, c, d, e, f, g] →
      ∃ j, crowded (fun i => (![a, b, c, d, e, f, g] : Fin 7 → Bool) (i + j)) := by
    decide +kernel
  have eq : ![b 0, b 1, b 2, b 3, b 4, b 5, b 6] = b := by funext i; fin_cases i <;> rfl
  have t := check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)
  rw [eq] at t
  exact t large

theorem sum7 (w : Fin 7 → ℤ) :
    ∑ i, w i = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [add_assoc]
  rfl

theorem indexed {n : ℕ} [NeZero n] {r : Fin n → W} (row : RimAt R h r) :
    ∑ x ∈ G.neighborFinset h, slot G h x = ∑ i, slot G h (r i) := by
  symm
  apply Finset.sum_bij (fun i _ => r i)
  · exact fun i _ => (G.mem_neighborFinset _ _).mpr (row.spoke i)
  · exact fun _ _ _ _ e => row.dist e
  · intro y hy
    obtain ⟨i, e⟩ := row.covers ((G.mem_neighborFinset _ _).mp hy)
    exact ⟨i, Finset.mem_univ _, e⟩
  exact fun _ _ => rfl

end
end FourColor.Augment.Local.Straight.Surround.Hinge
