import Mettapedia.QuantumTheory.YangMills.CenteredTileRestriction
import Mettapedia.QuantumTheory.YangMills.CenteredExteriorLaw
import Mettapedia.QuantumTheory.YangMills.WilsonCollectiveResponse

/-!
# Curvature through moving exterior restrictions

Minimize the corrected energy over completions of the observed links.
For propagation, also minimize its difference with the continuous saving.
The two minima need not use the same completion. Their difference gives
a continuous nonnegative saving determined entirely by the observations.

For a removed set of vertices, it suffices to remove their parent cells
at the next step. There is no condition on the fields hidden by either
restriction.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills

namespace WilsonPinnedIntegral

variable {X E : Type*} [DecidableEq X] [TopologicalSpace E]
  [CompactSpace E] [Nonempty E]
  (S : Finset X) (F : C(X → E, ℝ)) (b : X → E)

def minimum : C(X → E, ℝ) where
  toFun c := ⨅ w, F (pin S c w)
  continuous_toFun := WilsonCollectiveResponse.LocalRetention.min_lipschitz.continuous.comp
    (F.comp (pinMap S)).curry.continuous

theorem minimum_le {w : X → E} (hw : ∀ l ∈ S, b l = w l) : minimum S F b ≤ F w := by
  have he : pin S b w = w := by
    funext l
    by_cases h : l ∈ S <;> simp [pin,h,hw]
  exact (ciInf_le (isCompact_range ((F.comp (pinMap S)).curry b).continuous).bddBelow w).trans_eq
    (congrArg F he)

theorem le_minimum {a : ℝ} (h : ∀ w, (∀ l ∈ S, b l = w l) → a ≤ F w) :
    a ≤ minimum S F b :=
  le_ciInf fun w => h _ fun l hl => by simp [pin,hl]

theorem minimum_eq {c : X → E} (hc : ∀ l ∈ S, b l = c l) :
    minimum S F b = minimum S F c := by
  change (⨅ w, F (pin S b w)) = ⨅ w, F (pin S c w)
  refine iInf_congr fun w => congrArg F ?_
  funext l
  by_cases h : l ∈ S <;> simp [pin,h,hc]

end WilsonPinnedIntegral

namespace CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox
open Mettapedia.Combinatorics.PolymerGas.CoverBox.Packing
open WilsonPinnedIntegral (minimum minimum_le le_minimum minimum_eq)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k l : ℕ}

def observedBudget (k : ℕ) (q : Budget) (S : Finset (Box n × Axis)) (H : Finset (Box n)) :=
  minimum S ⟨fun V => budget k q V H, continuous_budget q H k⟩

def netBudget (k l : ℕ) (q : Budget) (S : Finset (Box n × Axis)) (H : Finset (Box n)) :=
  minimum S ⟨fun V => budget k q V H - sourceCredit k l q V H,
    (continuous_budget q H k).sub (continuous_credit q H k l)⟩

def observedCredit (k l : ℕ) (q : Budget) (S : Finset (Box n × Axis))
    (H : Finset (Box n)) := observedBudget k q S H - netBudget k l q S H

variable (q p : Budget) (S : Finset (Box n × Axis)) (V : Field (Box n) SU2)
    (H : Finset (Box n))

theorem observedBudget_local {W : Field (Box n) SU2} (he : ∀ l ∈ S, V l = W l) (k : ℕ) :
    observedBudget k q S H V = observedBudget k q S H W :=
  minimum_eq _ _ _ he

theorem observedCredit_local {W : Field (Box n) SU2} (he : ∀ l ∈ S, V l = W l) (k l : ℕ) :
    observedCredit k l q S H V = observedCredit k l q S H W := by
  simp only [observedCredit,ContinuousMap.sub_apply,observedBudget_local q S V H he,netBudget]
  rw [minimum_eq S _ V he]

theorem observedBudget_le {W : Field (Box n) SU2} (he : ∀ l ∈ S, V l = W l) (k : ℕ) :
    observedBudget k q S H V ≤ budget k q W H :=
  minimum_le _ _ _ he

theorem observedBudget_lower (hq : q.base ≤ 1) (k : ℕ) :
    ratio q * visible S V H (· ^ 2) ≤ observedBudget k q S H V := by
  refine le_minimum _ _ _ fun W he => ?_
  exact (mul_le_mul_of_nonneg_left (visible_squares S V H he)
    (show 0 ≤ ratio q from div_nonneg q.nonneg (by norm_num))).trans (budget_lower q W H hq k)

theorem observedCredit_nn (k l : ℕ) : 0 ≤ observedCredit k l q S H V := by
  refine sub_nonneg.mpr (le_minimum _ _ _ fun W he => ?_)
  exact (minimum_le _ _ _ he).trans (sub_le_self _ (credit_bounds q W H k l).1)

/-- Only the means used in the test have to be determined. -/
def determines (k : ℕ) (T : Finset (Box (dilate k n) × Axis)) (L : Finset (Box n × Axis)) :=
  ∀ (U W : Field (Box (dilate k n)) SU2), (∀ l ∈ T, U l = W l) →
    ∀ l ∈ L, (rectangle k n).center U l = (rectangle k n).center W l

theorem exterior_determines {O : Set (Box (dilate k n))} {A : Set (Box n)}
    (ha : Set.MapsTo (Exterior.parent k n) O A) :
    determines k (Exterior.kept O) (tollLinks H ∩ Exterior.kept A) := by
  intro U W he l hl
  have hh : Exterior.Agree O U W := fun i hi => he i (Exterior.mem_kept.mpr hi)
  exact Exterior.center_eq ha hh (Exterior.mem_kept.mp (mem_inter.mp hl).2)

variable (T : Finset (Box (dilate k n) × Axis)) (U : Field (Box (dilate k n)) SU2)
    (P : Finset (Box (dilate k n)))

theorem observedBudget_step (hk : 1 ≤ k)
    (hq : 4*q.base ≤ (radius k)^2) (hp : p.Follows q) (hl : 2*l ≤ (2*k+1)^q.h)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hd : determines k T (tollLinks H ∩ S)) :
    observedBudget k p S H V + observedCredit k l q T P U ≤
      observedBudget k q T P U + noisePrice k * linkNoise U V (tollLinks H ∩ S) := by
  rw [observedCredit,ContinuousMap.sub_apply]
  suffices hh : observedBudget k p S H V - noisePrice k * linkNoise U V (tollLinks H ∩ S) ≤
      netBudget k l q T P U by linarith only [hh]
  refine le_minimum _ _ _ fun W he => ?_
  have hn : linkNoise U V (tollLinks H ∩ S) = linkNoise W V (tollLinks H ∩ S) :=
    sum_congr rfl fun i hi => congrArg (fun x => SU2WilsonForwardNoise.square x (V i))
      (hd U W he i hi)
  have ha := observedBudget_le p S V H (W := polarFill W S V)
    (fun i hi => (polarFill_on S V W i hi).symm) k
  have hb := budget_step q p (polarFill W S V) H W P hk hq hp hl hin
  rw [polarFill_cost,← hn] at hb
  change _ ≤ budget k q W P - sourceCredit k l q W P
  linarith only [ha,hb,(credit_bounds q W P k l).2]

end CenteredTileBound.Exchange

end Mettapedia.QuantumTheory.YangMills
