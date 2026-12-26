import Mettapedia.QuantumTheory.YangMills.CenteredCellLift
import Mettapedia.QuantumTheory.YangMills.PuncturedPatch

/-!
# Transport of local frames through the centered SU(2) kernel

The input gauge need only align links between the cells in a given set.
The output gauge is its restriction to cell centers. The chord bound
for a draw keeps the radial loss of the path mean, even at mean zero.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

open CenteredConnectors CenteredWords CenteredTileBound
open WilsonPathDispersion (Letter Word)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion norm_quaternion)
open SU2WilsonForwardNoise (square)
open CellGauge (gap_inv gap_mul gap_one_mul)
open PuncturedGauge (chord)

variable {n : Axis → ℕ} {k : ℕ} {ε : ℝ}

theorem word_bound {U : Field (Box n) SU2} (h : ∀ l, gap (U l) 1 ≤ ε)
    (x : Box n) (w : Word) : gap (run (unit n) U x w) 1 ≤ w.length * ε := by
  induction w generalizing x with
  | nil => simp [run,chord.self]
  | cons a w ih =>
    have hr : gap (CenteredWords.read (unit n) U x a) 1 ≤ ε := by
      unfold CenteredWords.read
      split
      · rw [gap_inv]; exact h _
      · exact h _
    rw [run,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ ε]
    exact (gap_one_mul _ _ _).trans (add_le_add hr (ih _))

theorem path_bound {U : Field (Box n) SU2} (h : ∀ l, gap (U l) 1 ≤ ε) (he : 0 ≤ ε)
    (x : Box n) (a : Letter) {p : Choice} (hp : p ∈ paths k) :
    gap (path (unit n) k U x a p) 1 ≤ (10*k+1)*ε := by
  have hc (z : Box n) : gap (run (unit n) U z (connector p)) 1 ≤ 4*k*ε := by
    refine (word_bound h _ _).trans (mul_le_mul_of_nonneg_right ?_ he)
    exact_mod_cast length_connector hp
  rw [path]
  refine (gap_one_mul _ _ _).trans ?_
  rw [gap_inv]
  refine (add_le_add ((gap_one_mul _ _ _).trans
    (add_le_add (hc _) (word_bound h _ _))) (hc _)).trans_eq ?_
  simp only [cross,List.length_replicate]
  push_cast
  ring

/-- Aligned links with both endpoints in the selected cells. -/
def Frame (k : ℕ) {n : Axis → ℕ} (U : Field (Box (dilate k n)) SU2)
    (g : Box (dilate k n) → SU2) (S : Set (Box n)) (ε : ℝ) : Prop :=
  ∀ u i, parent k n u ∈ S → parent k n (u + unit _ i) ∈ S →
    gap (g u * U (u,i)) (g (u + unit _ i)) ≤ ε

variable [∀ i, NeZero (n i)] {U : Field (Box (dilate k n)) SU2}
  {g : Box (dilate k n) → SU2} {S : Set (Box n)} {x : Box n} {i : Axis}

set_option maxHeartbeats 600000 in
theorem Frame.path_close (h : Frame k U g S ε) (he : 0 ≤ ε)
    (hx : x ∈ S) (hy : x + unit n i ∈ S) {p : Choice} (hp : p ∈ paths k) :
    gap (path (unit _) k U (anchor k n x) (i,false) p)
      ((g (anchor k n x))⁻¹ * g (anchor k n (x + unit n i))) ≤ (10*k+1)*ε := by
  let O := (parent k n) ⁻¹' Sᶜ
  let W := gauge (unit _) g U
  let V : Field (Box (dilate k n)) SU2 := fun l => if touches O l then 1 else W l
  have hv : Agree O W V := fun l hl => (ite_eq_right hl).symm
  have hV (l) : gap (V l) 1 ≤ ε := by
    dsimp only [V]
    split
    · rwa [chord.self]
    next hl =>
      have hu := not_or.mp hl
      rw [← right _ _ (g (l.1 + unit _ l.2))]
      simp only [W,CenteredWords.gauge,inv_mul_cancel_right,one_mul]
      exact h l.1 l.2 (by simpa [O] using hu.1) (by simpa [O] using hu.2)
  have hc := path_bound hV he (anchor k n x) (i,false) hp
  have hm : Set.MapsTo (parent k n) O Sᶜ := fun _ hz => hz
  have hl : ¬ touches Sᶜ (x,i) := not_or.mpr ⟨not_not.mpr hx,not_not.mpr hy⟩
  have ht : anchor k n (x + unit n i) =
      anchor k n x + vector (unit (dilate k n)) k (i,false) := (rectangle k n).step x i
  rw [← path_eq hm hv x i hl hp] at hc
  unfold W at hc
  rw [path_gauge,← ht,← right _ _ (g (anchor k n (x + unit n i))),
    inv_mul_cancel_right,one_mul] at hc
  rwa [← left (g (anchor k n x)),mul_inv_cancel_left]


omit [∀ i, NeZero (n i)] in
theorem draw_bound (V : Field (Box n) SU2) (u : SU2)
    (hu : ∀ p ∈ paths k, gap (path (unit _) k U (anchor k n x) (i,false) p) u ≤ ε) :
    gap (V (x,i)) u ≤ noise (rectangle k n) U V x i + 2 * ε := by
  have hm : ‖(rectangle k n).center U (x,i) - quaternion u‖ ≤ ε := by
    let f (p : Choice) := quaternion (path (unit _) k U (anchor k n x) (i,false) p)
    let a := quaternion u
    let s := paths k
    have hs : 0 < (#s : ℝ) := by exact_mod_cast card_pos.mpr (paths_available k)
    change ‖(#s : ℝ)⁻¹ • (∑ p ∈ s, f p) - a‖ ≤ _
    rw [show (#s : ℝ)⁻¹ • (∑ p ∈ s, f p) - a = (#s : ℝ)⁻¹ • ∑ p ∈ s, (f p - a) by
          rw [sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,inv_smul_smul₀ hs.ne'],
        norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hs]
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (fun p hp => hu p hp)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul]

  let a := quaternion u
  let v := quaternion (V (x,i))
  let m := (rectangle k n).center U (x,i)
  have h := approaching (V (x,i)) m
    (norm_mean_le (unit _) k U (anchor k n x) (i,false))
  have he : 1 - ‖m‖ ≤ ‖m-a‖ := by
    have := norm_le_norm_sub_add a m
    rw [norm_sub_rev] at this
    have ha : ‖a‖ = 1 := norm_quaternion _
    linarith
  change ‖v-a‖ ≤ Real.sqrt (square m (V (x,i))) + _
  refine (norm_sub_le_norm_sub_add_norm_sub v m a).trans ?_
  change ‖v - m‖ ≤ _ at h
  change ‖m-a‖ ≤ _ at hm
  linarith only [hm,he,h]

theorem Frame.output (h : Frame k U g S ε) (he : 0 ≤ ε) (V : Field (Box n) SU2)
    (hx : x ∈ S) (hy : x + unit n i ∈ S) :
    gap (g (anchor k n x) * V (x,i)) (g (anchor k n (x + unit n i))) ≤
      noise (rectangle k n) U V x i + 2 * ((10*k+1)*ε) := by
  have hh := draw_bound V _ (fun _ hp => h.path_close he hx hy hp)
  rwa [← left (g (anchor k n x)),mul_inv_cancel_left] at hh

theorem Frame.increment (h : Frame k U g S ε) (he : 0 ≤ ε) (V : Field (Box n) SU2)
    (hx : x ∈ S) (hy : x + unit n i ∈ S) :
    gap (g (anchor k n x)) (g (anchor k n (x + unit n i))) ≤
      gap (V (x,i)) 1 + noise (rectangle k n) U V x i + 2 * ((10*k+1)*ε) := by
  have hl (a b : SU2) : gap a (a*b) = gap b 1 := by
    rw [symm,← left a b 1,mul_one]
  rw [add_assoc]
  refine (triangle _ _ _).trans (add_le_add ?_ (h.output he V hx hy))
  exact (hl _ _).le

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior
