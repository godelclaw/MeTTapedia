import Mettapedia.QuantumTheory.YangMills.CenteredTileSource
import Mettapedia.QuantumTheory.YangMills.WilsonSymmetricVariation
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedJets

/-!
# Curvature on a specified set of output links

Replace all other links by the polar directions of their means. This
preserves the faces being tested and removes the entire discrepancy
of each unused link, including the case of zero mean. The deterministic
estimate requires no regularity or distributional assumption on the
other output links.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open SU2WilsonAveragedJets (polar soft_link_identity)
open SU2WilsonForwardNoise (square_nonneg)
open WilsonPinnedIntegral (pin)

variable {n : Axis → ℕ} {k : ℕ}

def keptFace (S : Finset (Box n × Axis)) (x : Box n) (i j : Axis) : Prop :=
  ∀ r, faceLinks (unit n) x i j r ∈ S

def visible (S : Finset (Box n × Axis)) (V : Field (Box n) SU2)
    (H : Finset (Box n)) (f : ℝ → ℝ) :=
  ∑ x ∈ H, ∑ i, ∑ j, if keptFace S x i j then f (front V x i j) else 0

def linkNoise (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (S : Finset (Box n × Axis)) :=
  ∑ l ∈ S, SU2WilsonForwardNoise.square ((rectangle k n).center U l) (V l)

def polarFill (U : Field (Box (dilate k n)) SU2) (S : Finset (Box n × Axis))
    (V : Field (Box n) SU2) :=
  pin S V fun l => polar ((rectangle k n).center U l)

variable (S : Finset (Box n × Axis)) (V : Field (Box n) SU2) (H : Finset (Box n))
  (U : Field (Box (dilate k n)) SU2) (P : Finset (Box (dilate k n)))

theorem visible_le {W : Field (Box n) SU2} (he : ∀ l ∈ S, V l = W l)
    {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ u → 0 ≤ f u) :
    visible S V H f ≤ ∑ x ∈ H, ∑ i, ∑ j, f (front W x i j) := by
  refine sum_le_sum fun x _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · next h =>
      have heq : V ∘ faceLinks (unit n) x i j = W ∘ faceLinks (unit n) x i j :=
        funext fun r => he _ (h r)
      have hh := congrArg StrongCouplingCrossing.holonomy heq
      unfold front curve
      exact le_of_eq (congrArg (fun z => f (gap z 1)) hh)
  · exact hf _ (front_nn ..)

theorem linkNoise_nn : 0 ≤ linkNoise (k := k) U V S :=
  sum_nonneg fun _ _ => square_nonneg _ _

theorem polarFill_on (l) (hl : l ∈ S) : polarFill (k := k) U S V l = V l :=
  by simp [polarFill, pin, hl]

theorem polarFill_cost :
    patchNoise k n U (polarFill U S V) H = linkNoise U V (tollLinks H ∩ S) := by
  have he (l) : SU2WilsonForwardNoise.square ((rectangle k n).center U l) (polarFill U S V l) =
      if l ∈ S then SU2WilsonForwardNoise.square ((rectangle k n).center U l) (V l) else 0 := by
    by_cases h : l ∈ S
    · rw [polarFill_on S V U _ h,ite_eq_left h]
    · simp only [polarFill,pin,ite_eq_right h,SU2WilsonForwardNoise.square,
        soft_link_identity,sub_self,norm_zero,
        OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,zero_pow,mul_zero]
  have hs : ∑ l ∈ tollLinks H, SU2WilsonForwardNoise.square ((rectangle k n).center U l) (polarFill U S V l) =
      linkNoise U V (tollLinks H ∩ S) := by
    simp_rw [he]
    rw [← sum_filter,filter_mem_eq_inter]
    rfl
  rw [← hs,tollLinks,sum_product,patchNoise,sum_comm]
  simp only [noise,Real.sq_sqrt (square_nonneg _ _)]

theorem visible_squares {W : Field (Box n) SU2} (he : ∀ l ∈ S, V l = W l) :
    visible S V H (· ^ 2) ≤ faces W H 2 := by
  rw [faces,reorder]
  exact visible_le S V H he (f := (· ^ 2)) fun _ _ => sq_nonneg _

variable [∀ i, NeZero (n i)]

/-- Any selection of output links suffices. The input cubic reserve is
unchanged, as is the cost per link. -/
theorem selected_descent (hk : 1 ≤ k)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    (hu : ∀ y ∈ P, ∀ i j, front U y i j ≤ radius k) :
    visible S V H (fun x => corrected k x + x^3) + faces U P 3 ≤
      energy k U P + noisePrice k * linkNoise U V (tollLinks H ∩ S) := by
  let W := polarFill U S V
  have he : visible S V H (fun x => corrected k x + x^3) ≤ energy k W H + faces W H 3 := by
    have hh := visible_le S V H (W := W) (fun l hl => (polarFill_on S V U l hl).symm)
      (f := fun x => corrected k x + x^3)
      (fun x hx => add_nonneg (corrected_nn k x) (pow_nonneg hx _))
    rw [faces,reorder]
    simpa only [energy,density,sum_add_distrib] using hh
  have hm := (multiplicity U W H).trans
    (mul_le_mul_of_nonneg_left (polarFill_cost S V H U).le (by norm_num))
  have hl := local_pos k
  unfold noisePrice
  linarith only [he,descent U W hk hin hu,
    mul_le_mul_of_nonneg_left hm (show 0 ≤ localFactor k + 1280 by positivity)]

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
