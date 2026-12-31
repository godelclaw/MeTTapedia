import MettapediaFourColor.StraightIsolatedNecklace
import MettapediaFourColor.StraightIsolatedEuler
import MettapediaFourColor.StraightPoleThree

/-!
# Which circular words supply a wheel repair
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary


open Incidence
namespace Transfer

variable {n : ℕ}

def crowded (y : Pattern n) : Bool :=
  decide (n + 5 < (∑ i, if y i then 0 else 1) + 7)

def across {k : ℕ} [NeZero k] (C : Template n k) (y : Pattern n) : Bool :=
  decide (∃ j : Index n, ∀ i, C.shape.width i = 1 → y (j+i) = false)

def covered {k : ℕ} [NeZero k] (cs : List (Template n k)) (y : Pattern n) :=
  cs.any fun c => across c y || across c.mirror y

end Transfer

open Transfer
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}


variable (apart : Independent G) (h : StripRules R)
    (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
    (u : Index n → View)
local notation "z" => (places R d : Index n → W)
variable (ok : ∀ i : Index n, Named G (places R d i) (places R d (i - 1))
    (places R d (i + 1)) (rim R d i) (u i))

include geo apart high ok

omit [Fintype W] in
theorem true_size [Finite W] (i : Index n) : (u i).size = G.degree (z i) := by
  rw [← View.size_plain,(ok i).read]
  exact (rim_read geo apart d high i).1

omit apart ok
variable (alone : ¬Touch G d.fst) (sizes : ∀ i, (u i).size = 5 → G.degree (places R d i) = 5)
include num h alone sizes

theorem not_crowded (small : n + 5 ≤ 9) (j : Index n) :
    Transfer.crowded (Transfer.ring (Transfer.offset u j)) = false := by
  have t := small_lone geo h.toLastRules high (num.symm ▸ small) alone
  let c (v) : ℕ := if G.degree v = 5 then 1 else 0
  have read := sum_petals d num geo.cyclic c
  have m : (rim_fives G d.fst).card = ∑ i : Index n, c (petal R d i) := by
    refine Eq.trans ?_ read
    unfold c
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    rfl
  have r : (∑ i, if Transfer.ring (Transfer.offset u j) i then 0 else 1) ≤
      ∑ i : Index n, c (petal R d i) := by
    refine le_trans ?_ (Equiv.sum_comp ((Equiv.addLeft j).trans (Equiv.neg _))
      (fun k => c (petal R d k))).le
    apply Finset.sum_le_sum
    intro i _
    change _ ≤ c (places R d (j+i))
    by_cases q : (u (j+i)).size = 5
    · simp [c,sizes _ q,Transfer.ring, Transfer.offset,q]
    simp [Transfer.ring, Transfer.offset,q]
  rw [m,num] at t
  unfold Transfer.crowded
  exact decide_eq_false (by omega)

theorem not_covered {w : ℕ} [NeZero w] (cs : List (Template n w)) (j : Index n) :
    Transfer.covered cs (Transfer.ring (Transfer.offset u j)) = false := by
  have deny (C : Template n w) : ¬ Transfer.across C (Transfer.ring (Transfer.offset u j)) := by
    intro test
    obtain ⟨k,hit⟩ := of_decide_eq_true test
    refine h.bad _ high alone (fit_rim geo C.numbered C.win d num ?_ (-(j+k)) ?_)
    · intro i
      have := geo.minimum_degree (petal R d i)
      have bound : G.degree (petal R d i) ≤ 6 :=
        le_of_not_gt fun b => alone ⟨_,petal_adjacent R d _,b⟩
      omega
    intro i hi
    rw [show -(j+k)-i = -(j+(k+i)) by abel]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change G.degree (places R d (j+(k+i))) = 5
    apply sizes
    simpa [Transfer.ring,Transfer.offset] using hit i hi
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨c,_,b⟩ := List.any_eq_true.mp hit
  exact (Bool.or_eq_true _ _ |>.mp b).elim (deny c) (deny c.mirror)


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
