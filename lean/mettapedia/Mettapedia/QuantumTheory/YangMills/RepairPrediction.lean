import Mettapedia.QuantumTheory.YangMills.RepairLinearization
import Mettapedia.QuantumTheory.YangMills.RepairCylinder

/-!
# Comparing a punctured prediction to the original additive prediction

On a branch of positive weight a changed mean requires a large
original face in its finite patch. This gives a quadratic comparison
to the linear prediction on the original links, including when the
new mean is zero. No derivatives of the replacement are needed.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion RealInnerProductSpace Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open WilsonPathDispersion (Letter)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion norm_quaternion)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)

variable {D r : ℝ} {a b : Color}

/-- The values a and b are respectively an actual color and its additive model. -/
structure Sample (D : ℝ) (a b : Color) : Prop where
  size : ‖a‖ ≤ 2*D
  error : ‖a-b‖ ≤ D^2

theorem Sample.widen (h : Sample D a b) (hd : D ≤ r) : Sample r a b := by
  have hn : 0 ≤ D := by linarith only [norm_nonneg a,h.size]
  exact ⟨h.size.trans (by linarith only [hd]),h.error.trans (pow_le_pow_left₀ hn hd _)⟩

theorem Approx.sample {u : SU2} (h : Approx u a D) :
    Sample D (SU2WilsonCoordinates.vector u) a :=
  ⟨(spin_bound u).trans (h.chord.trans (by linarith only [h.nn])),
    h.error.trans (by linarith only [sq_nonneg D])⟩

variable {X : Type} [AddCommGroup X] (e : Axis → X) (k : ℕ) (U : Field X SU2)
    {x : X} {l : Letter}

theorem changed_draw (v : SU2) {q : ℍ} (hq : ‖q‖ ≤ 1) (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hp : ∀ p ∈ paths k, costPath e k U x l p ≤ D)
    (hc : 2 ≤ r ∨ q = mean e k U x l) :
    let B := draw q v + 3*D + r
    gap v 1 ≤ B ∧
      Sample B (force q v)
        ((2:ℝ) • (SU2WilsonCoordinates.vector v - addMean e k (links U) x l)) := by
  have hn : 0 ≤ draw q v := Real.sqrt_nonneg _
  dsimp only
  refine ⟨?_,(force_le hq v).trans (by linarith only [hr,hd]),?_⟩
  · rcases hc with h|rfl
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_quaternion,norm_quaternion]
      linarith only [h,hd,hn]
    · linarith only [output_chord e U k v hp,hr,hd]
  · rcases hc with h|rfl
    · have hmean : ‖addMean e k (links U) x l‖ ≤ D :=
        average_estimate k fun p h => (path_approx e U k x l p).linear.trans (hp p h)
      have hs : ‖SU2WilsonCoordinates.vector v‖ ≤ 2 := by
        apply (spin_bound _).trans
        apply (norm_sub_le _ _).trans
        rw [norm_quaternion,norm_quaternion]
        norm_num
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hh := (norm_sub_le _ _).trans (add_le_add hs hmean)
      have hg := mul_le_mul_of_nonneg_right
        (show 2 ≤ draw q v + 3*D + r by linarith only [hn,hd,h])
        (show 0 ≤ draw q v + 3*D + r by positivity)
      linarith only [hg,force_le hq v,hh,hd,h]
    · exact (force_linear e U k v hp).trans
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hr) _)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k} (S : Scheme k)
    {F : Field (Box n) SU2} {A : Box n → Bool}

def witnessRadius (S : Scheme k) := patchRadius k + S.m + 2

theorem changed_witness (choice : Test.Draw n) (hp : S.T.prob F A ≠ 0)
    (x : Box n) (l : Letter)
    (hc : mean (unit n) k (S.replaced choice A F) x l ≠ mean (unit n) k F x l) :
    ∃ y ∈ box (witnessRadius S) x, ∃ i j, S.T.θ/2 < front F y i j := by
  by_contra he
  apply hc
  refine mean_on _ _ fun z hz i => ?_
  have h : ¬∃ o ∈ S.T.chosen (Test.priority choice) A, z ∈ box S.m o := by
    rintro ⟨o,ho,hzo⟩
    obtain ⟨y,hy,i,j,hf⟩ := positive_peak F o
    have hh := (Test.checked hp (Test.mem_chosen.mp ho).1).1
    rw [hf] at hh
    exact he ⟨y,CoverBox.add (CoverBox.add hz (CoverBox.symm hzo)) hy,i,j,hh⟩
  unfold replaced LocalAxes.assemble LocalAxes.edge
  apply dite_eq_right
  rintro ⟨o,ho⟩
  obtain ⟨ho,hz',_⟩ := mem_filter.mp ho
  exact h ⟨o,ho,hz'⟩

/-- The measured draw uses the replacement, while both the additive
path average and the chord sum use the original links. -/
theorem prediction (choice : Test.Draw n) (hp : S.T.prob F A ≠ 0)
    (x : Box n) (l : Letter) (v : SU2) (hd : 0 ≤ D) (hr : 0 ≤ r)
    (hw : ∀ y ∈ box (witnessRadius S) x, ∀ i j, front F y i j ≤ r)
    (hu : ∀ p ∈ paths k, costPath (unit n) k F x l p ≤ D) :
    let q := mean (unit n) k (S.replaced choice A F) x l
    let B := draw q v + 3*D + 4*r/S.T.θ
    gap v 1 ≤ B ∧
      Sample B (force q v)
        ((2:ℝ) • (SU2WilsonCoordinates.vector v - addMean (unit n) k (links F) x l)) := by
  have ht := S.T.θ_pos
  refine changed_draw (unit n) k F v (norm_mean_le _ _ _ _ _) (by positivity) hd hu ?_
  apply or_iff_not_imp_right.mpr
  intro hc
  obtain ⟨y,hy,i,j,h⟩ := changed_witness S choice hp x l hc
  exact (le_div_iff₀ ht).mpr (by linarith only [h,hw y hy i j])

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action
