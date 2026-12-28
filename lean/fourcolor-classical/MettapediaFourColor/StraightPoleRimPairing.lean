import MettapediaFourColor.StraightPolePackedTrim

/-!
# Transporting disjoint pairs to the sphere
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

namespace Incidence

variable (h : StripRules R)
include geo h

theorem rim_pairing {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) (safe : quietRim G d.fst) (free : ¬forkAt G d.fst) :
    let f := fun i : Index n => G.degree (petal R d i) = 5
    (∀ i, f i → f (i+2) → f (i+1)) ∧
    ∃ w : ℕ, (rim_fives G d.fst).card + (singles G d.fst).card ≤ 2*w ∧
      2*w ≤ (Finset.univ.filter f).card + (Finset.univ.filter (trim f)).card := by
  let z : Index n → W := petal R d
  let f (i) := G.degree (z i) = 5
  let p (i) := privateFive G (z i)
  have pair (i) : Corner R d.fst (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
  have ne (i) : z i ≠ z (i+2) := by
    intro eq
    have v := steps (i+1)
    rw [add_sub_cancel_right,show i+1+1 = i+2 by abel] at v
    exact v (petal_injective R d geo.cyclic num eq)
  have count (g : W → Prop) [DecidablePred g] :
      (Finset.univ.filter fun i => g (z i)).card = ((G.neighborFinset d.fst).filter g).card := by
    have read := sum_petals d num geo.cyclic (fun v => if g v then (1 : ℕ) else 0)
    rw [← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,smul_eq_mul,
      smul_eq_mul,mul_one,mul_one] at read
    exact read.symm
  let e (i) := domino G d.fst (z i) (z (i+1))
  have hit (i) (l : f i) (r : f (i+2)) : e i ∨ e (i+1) := by
    have q := pair (i+1)
    rw [show i+1+1 = i+2 by abel] at q
    unfold e
    rw [show i+1+1 = i+2 by abel]
    exact paired_middle geo h high safe (pair i) q (ne i) l r
  have disjoint (i) (m : e i) : ¬e (i+1) := by
    intro k
    unfold e at k
    have q := pair (i+1)
    rw [show i+1+1 = i+2 by abel] at q k
    exact paired_once geo safe.1 free (pair i).1 q.1 q.2.1
      (Corner.rotate _ geo.triangular (pair i)).1 (Corner.rotate _ geo.triangular q).1
      (ne i) m k
  constructor
  · intro i l r
    rcases hit i l r with m|m
    · exact m.2.1
    exact m.1
  unfold singles rim_fives
  rw [← count (fun v => G.degree v = 5),← count (privateFive G)]
  refine domino_count f p e (fun _ q => q.1) ?_ hit
  intro i m
  have v := domino_free high (pair i).1 (pair i).2.1 m
  exact ⟨m.1,m.2.1,v.1,v.2,disjoint _ m⟩

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
