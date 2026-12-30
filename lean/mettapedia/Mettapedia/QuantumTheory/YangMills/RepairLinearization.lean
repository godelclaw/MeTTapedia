import Mettapedia.QuantumTheory.YangMills.RepairAction
import Mettapedia.QuantumTheory.YangMills.CenteredCellLift

/-!
# An all-amplitude linearization of the centered paths

Use the imaginary parts of the links as the additive one-form.
A quadratic error in a sum of link chords is stable under ordered
multiplication, reversal and averaging. The resulting estimate on the
actual noise vector uses no logarithm or division by the mean.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion RealInnerProductSpace Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open WilsonPathDispersion (Letter Word)
open WilsonCenteredPaths (average)
open SU2CenteredBlock.CellGauge (gap_one_mul gap_inv)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion quaternion_mul quaternion_one vectorL vectorCLM
  vectorCLM_apply vectorL_real norm_vectorCLM_le)
open SU2WilsonAveragedLinearization (quaternion_inv_star)

local notation "spin" => SU2WilsonCoordinates.vector

variable {u v : SU2} {a b : Color} {c d : ℝ}

theorem spin_inv (u : SU2) : spin u⁻¹ = -spin u := by
  unfold SU2WilsonCoordinates.vector
  rw [quaternion_inv_star]
  ext i
  fin_cases i <;> simp [vectorL]

theorem proj_bound (q : ℍ) : ‖vectorL q‖ ≤ ‖q‖ := by
  rw [← vectorCLM_apply]
  exact (vectorCLM.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) norm_vectorCLM_le)

theorem spin_bound (u : SU2) : ‖spin u‖ ≤ gap u 1 := by
  have hh := proj_bound (quaternion u - quaternion 1)
  rw [map_sub,quaternion_one,show vectorL (1:ℍ) = 0 from vectorL_real 1,sub_zero] at hh
  simpa only [SU2WilsonCoordinates.vector,gap,quaternion_one] using hh

theorem spin_mul (u v : SU2) :
    ‖spin (u*v) - (spin u + spin v)‖ ≤ gap u 1 * gap v 1 := by
  have hh := proj_bound ((quaternion u - 1) * (quaternion v - 1))
  rw [norm_mul, sub_mul, mul_sub, ← quaternion_mul, mul_one, one_mul, map_sub,
    map_sub, map_sub, show vectorL (1:ℍ) = 0 from vectorL_real 1,sub_zero,sub_sub] at hh
  simpa only [SU2WilsonCoordinates.vector,gap,quaternion_one] using hh

structure Approx (u : SU2) (a : Color) (c : ℝ) : Prop where
  chord : gap u 1 ≤ c
  linear : ‖a‖ ≤ c
  error : ‖spin u - a‖ ≤ c^2/2

theorem Approx.nn (h : Approx u a c) : 0 ≤ c := le_trans (norm_nonneg _) h.linear

theorem Approx.widen (h : Approx u a c) (hd : c ≤ d) : Approx u a d :=
  ⟨h.chord.trans hd, h.linear.trans hd, h.error.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ h.nn hd _) (by norm_num))⟩

theorem Approx.single (u : SU2) : Approx u (spin u) (gap u 1) :=
  ⟨le_rfl,spin_bound _,by rw [sub_self,norm_zero]; positivity⟩

theorem Approx.one : Approx 1 0 0 := by
  simpa [gap] using Approx.single 1

theorem Approx.inv (h : Approx u a c) : Approx u⁻¹ (-a) c := by
  exact ⟨by rw [gap_inv]; exact h.chord, by rw [norm_neg]; exact h.linear, by
    rw [spin_inv,neg_sub_neg,norm_sub_rev]; exact h.error⟩

theorem Approx.mul (hu : Approx u a c) (hv : Approx v b d) :
    Approx (u*v) (a+b) (c+d) := by
  refine ⟨(gap_one_mul _ _ _).trans (add_le_add hu.chord hv.chord),
    (norm_add_le _ _).trans (add_le_add hu.linear hv.linear), ?_⟩
  have he := (spin_mul u v).trans (mul_le_mul hu.chord hv.chord (norm_nonneg _) hu.nn)
  have he' : ‖spin u + spin v - (a+b)‖ ≤ c^2/2 + d^2/2 := by
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add hu.error hv.error)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (spin u + spin v) _).trans
    ((add_le_add he he').trans (le_of_eq (by ring)))

variable {X : Type} [AddCommGroup X] (e : Axis → X) (U : Field X SU2)

def links (U : Field X SU2) : Field X Color := fun l => spin (U l)

def addRead (B : Field X Color) (x : X) (a : Letter) :=
  if a.2 then -B (x - e a.1,a.1) else B (x,a.1)

theorem read_spin (x : X) (a : Letter) :
    addRead e (links U) x a = spin (CenteredWords.read e U x a) := by
  simp only [addRead,links,CenteredWords.read]
  split <;> simp only [spin_inv]

def walk (B : Field X Color) (x : X) : Word → Color
  | [] => 0
  | a :: w => addRead e B x a + walk B (x + delta e a) w

def length (x : X) : Word → ℝ
  | [] => 0
  | a :: w => gap (CenteredWords.read e U x a) 1 + length (x + delta e a) w

theorem walk_approx (x : X) (w : Word) :
    Approx (run e U x w) (walk e (links U) x w) (length e U x w) := by
  induction w generalizing x with
  | nil => exact Approx.one
  | cons a w ih =>
    rw [run,walk,length,read_spin]
    exact (Approx.single _).mul (ih _)

def curl (B : Field X Color) (x : X) (a b : Letter) :=
  addRead e B x a + addRead e B (x + delta e a) b -
  addRead e B (x + delta e b) a - addRead e B x b

def perimeter (x : X) (a b : Letter) :=
  gap (CenteredWords.read e U x a) 1 + gap (CenteredWords.read e U (x + delta e a) b) 1 +
  gap (CenteredWords.read e U (x + delta e b) a) 1 + gap (CenteredWords.read e U x b) 1

theorem face_approx (x : X) (a b : Letter) :
    Approx (face e U x a b) (curl e (links U) x a b) (perimeter e U x a b) := by
  simp only [face,curl,read_spin,sub_eq_add_neg,perimeter]
  exact (((Approx.single _).mul (Approx.single _)).mul (Approx.single _).inv).mul
    (Approx.single _).inv

variable (k : ℕ)

def addPath (k : ℕ) (B : Field X Color) (x : X) (a : Letter) (p : Choice) :=
  walk e B x (connector p) +
    walk e B (x + lengthVec e (connector p)) (cross k a) -
    walk e B (x + CenteredWords.vector e k a) (connector p)

def costPath (k : ℕ) (U : Field X SU2) (x : X) (a : Letter) (p : Choice) :=
  length e U x (connector p) +
    length e U (x + lengthVec e (connector p)) (cross k a) +
    length e U (x + CenteredWords.vector e k a) (connector p)

theorem path_approx (x : X) (a : Letter) (p : Choice) :
    Approx (path e k U x a p) (addPath e k (links U) x a p) (costPath e k U x a p) := by
  rw [path,addPath,sub_eq_add_neg,costPath]
  exact ((walk_approx e U _ _).mul (walk_approx e U _ _)).mul (walk_approx e U _ _).inv

def addMean (B : Field X Color) (x : X) (a : Letter) :=
  average k fun p => addPath e k B x a p

theorem exact_force (x : X) (a : Letter) (v : SU2) :
    force (mean e k U x a) v =
      (2:ℝ) • average k (fun p => spin (v * (path e k U x a p)⁻¹)) := by
  simp only [force,mean,average,SU2WilsonCoordinates.vector,quaternion_mul,quaternion_inv_star,
    Quaternion.star_smul,star_sum,mul_smul_comm,mul_sum,map_smul,map_sum]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem constant_average (v : E) : average k (fun _ => v) = v := by
  have hp : (0:ℝ) < #(paths k) := by rw [paths_card]; positivity
  rw [average,sum_const,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hp.ne']

theorem average_sub (f g : Choice → E) :
    average k (fun p => f p - g p) = average k f - average k g := by
  rw [average,average,average,sum_sub_distrib,smul_sub]

theorem average_estimate {f : Choice → E} {r : ℝ} (h : ∀ p ∈ paths k, ‖f p‖ ≤ r) :
    ‖average k f‖ ≤ r := by
  have hp : (0:ℝ) < #(paths k) := by rw [paths_card]; positivity
  rw [average,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hp]
  exact (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

variable {x : X} {l : Letter} {D : ℝ}

theorem output_chord (v : SU2)
    (h : ∀ p ∈ paths k, costPath e k U x l p ≤ D) :
    gap v 1 ≤ draw (mean e k U x l) v + 2*D := by
  let m := mean e k U x l
  have hm : ‖m - quaternion 1‖ ≤ D := by
    unfold m mean
    rw [← constant_average k (quaternion 1),← average_sub]
    exact average_estimate k fun p hp => (path_approx e U k x l p).chord.trans (h p hp)
  have he : 1 - ‖m‖ ≤ ‖m - quaternion 1‖ := by
    have hh := norm_le_norm_sub_add (quaternion 1) m
    rw [SU2WilsonCoordinates.norm_quaternion,norm_sub_rev] at hh
    linarith only [hh]
  refine (norm_sub_le_norm_sub_add_norm_sub _ m _).trans ?_
  have hw : ‖quaternion v - m‖ ≤ draw m v + (1-‖m‖) :=
    approaching v m (norm_mean_le _ _ _ _ _)
  change _ ≤ draw m v + _
  linarith only [hw,hm,he]

/-- Every path uses the same oriented link variables in its
additive and group evaluations. The estimate holds at a zero of
the mean as well as at unit norm. -/
theorem force_linear (v : SU2)
    (h : ∀ p ∈ paths k, costPath e k U x l p ≤ D) :
    ‖force (mean e k U x l) v - (2:ℝ) • (spin v - addMean e k (links U) x l)‖ ≤
      (draw (mean e k U x l) v + 3*D)^2 := by
  rw [exact_force,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
    addMean,← constant_average k (spin v),← average_sub,← average_sub]
  rw [← le_div_iff₀' (by norm_num : (0:ℝ)<2)]
  refine average_estimate k fun p hp => ?_
  rw [sub_eq_add_neg (spin v)]
  apply (((Approx.single v).mul (path_approx e U k x l p).inv).widen _).error
  linarith only [output_chord e U k v h,h p hp]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action
