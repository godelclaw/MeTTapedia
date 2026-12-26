import Mettapedia.QuantumTheory.YangMills.CenteredExteriorLaw
import Mettapedia.QuantumTheory.YangMills.CenteredExteriorPatch

/-!
# Volume-independent energy estimates away from a removed cube

Charge fine plaquettes and outgoing kernel penalties only where they
survive. The curvature estimate propagates forward without a tree
condition. In the converse direction the mass estimate in forest
coordinates also reads the exterior link values at the output.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube

open CenteredConnectors CenteredWords CenteredTileBound
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)
open CellGauge (energy charge charge_nn)
open CenteredTileBound.Exchange (linkNoise)
open SU2WilsonForwardNoise (square_nonneg)

variable {n : Axis → ℕ} {R D k : ℕ}

def links (R : ℕ) {n : Axis → ℕ} [∀ i, NeZero (n i)] (o : Box n) :=
  Exterior.kept (box R o : Set (Box n))

theorem mem_links {n : Axis → ℕ} [∀ i, NeZero (n i)] {o : Box n} {l : Box n × Axis} :
    l ∈ links R o ↔ linkSet R o l.1 l.2 := by
  rw [links,mem_kept,touches,not_or]
  rfl

def linkPart (R : ℕ) {n : Axis → ℕ} (o : Box n) (w : Field (Box n) ℝ) (x : Box n) :=
  ∑ i, if linkSet R o x i then w (x,i) else 0

def facePart (R : ℕ) {n : Axis → ℕ} (o : Box n) (U : Field (Box n) SU2) (x : Box n) :=
  ∑ i, ∑ j, charge (faceSet R o) U x i j

def normPart {n : Axis → ℕ} (U : Field (Box n) SU2) (l : Box n × Axis) := gap (U l) 1 ^ 2

def kernelPart {n : Axis → ℕ} {k : ℕ} (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (l : Box n × Axis) := noise (rectangle k n) U V l.1 l.2 ^ 2

theorem linkPart_nn (o : Box n) {w : Field (Box n) ℝ} (hw : ∀ l, 0 ≤ w l) (x : Box n) :
    0 ≤ linkPart R o w x :=
  sum_nonneg fun i _ => by split; exact hw _; exact le_rfl

theorem link_le {o x : Box n} {i : Axis} {w : Field (Box n) ℝ} (hw : ∀ l, 0 ≤ w l)
    (h : linkSet R o x i) : w (x,i) ≤ linkPart R o w x := by
  refine le_trans ?_ (single_le_sum (fun j _ => ?_) (mem_univ i))
  · rw [ite_eq_left h]
  · split; exact hw _; exact le_rfl

theorem facePart_nn (o : Box n) (U : Field (Box n) SU2) (x : Box n) :
    0 ≤ facePart R o U x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => charge_nn ..

theorem face_le {o x : Box n} {i j : Axis} (U : Field (Box n) SU2)
    (h : faceSet R o x i j) : front U x i j ^ 2 ≤ facePart R o U x := by
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => charge_nn ..) (mem_univ i))
  refine le_trans ?_ (single_le_sum (fun _ _ => charge_nn ..) (mem_univ j))
  rw [charge,ite_eq_left h]

variable [∀ i, NeZero (n i)]

def mass (R : ℕ) {n : Axis → ℕ} [∀ i, NeZero (n i)] (o : Box n) (U : Field (Box n) SU2) :=
  ∑ l ∈ links R o, normPart U l

theorem sum_links (R : ℕ) (o : Box n) (w : Field (Box n) ℝ) :
    (∑ x, linkPart R o w x) = ∑ l ∈ links R o, w l := by
  have hh : links R o = univ.filter (fun l : Box n × Axis => linkSet R o l.1 l.2) := by
    ext; simp only [mem_links,mem_filter,mem_univ,true_and]
  rw [hh,sum_filter,Fintype.sum_prod_type]
  rfl

theorem sum_kernel (R : ℕ) (o : Box n) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) :
    (∑ x, linkPart R o (kernelPart U V) x) = linkNoise U V (links R o) := by
  rw [sum_links]
  exact sum_congr rfl fun _ _ => Real.sq_sqrt (square_nonneg _ _)

theorem sum_parent (k : ℕ) (f : Box n → ℝ) :
    ∑ y, f (parent k n y) = (2*(k:ℝ)+1)^4 * ∑ z, f z := by
  rw [← cells k,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl (g := fun _ => f x) (fun z hz => congrArg f (parent_point x hz)),
    sum_const,nsmul_eq_mul,tile_card]
  push_cast
  rfl

theorem overlap (r : ℕ) {w : Box n → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ x, ∑ y ∈ box r x, w y ≤ (2*(r:ℝ)+1)^4 * ∑ y, w y := by
  have he (x : Box n) : ∑ y ∈ box r x, w y = ∑ y, if x ∈ box r y then w y else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext y
    simpa using (show y ∈ box r x ↔ x ∈ box r y from ⟨CoverBox.symm,CoverBox.symm⟩)
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h : univ.filter (fun x => x ∈ box r y) = box r y := by ext; simp
  rw [h]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast CoverBox.card r y) (hw y)

variable {o x : Box (dilate k n)} {U : Field (Box (dilate k n)) SU2}
  {V : Field (Box n) SU2} {w : Field (Box n) ℝ}

def site (R : ℕ) {n : Axis → ℕ} {k : ℕ} (o : Box (dilate k n)) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (w : Field (Box n) ℝ) (x : Box (dilate k n)) :=
  facePart R o U x + (linkPart R (parent k n o) (kernelPart U V) (parent k n x) +
    linkPart R (parent k n o) w (parent k n x))

def total (R D : ℕ) {n : Axis → ℕ} {k : ℕ} (o : Box (dilate k n))
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (w : Field (Box n) ℝ) (x : Box (dilate k n)) :=
  ∑ y ∈ box (fineRadius k R D) x, site R o U V w y

omit [∀ i, NeZero (n i)] in
theorem site_nn (hw : ∀ l, 0 ≤ w l) : 0 ≤ site R o U V w x :=
  add_nonneg (facePart_nn ..) (add_nonneg (linkPart_nn _ (fun _ => sq_nonneg _) _)
    (linkPart_nn _ hw _))

omit [∀ i, NeZero (n i)] in
theorem total_nn (hw : ∀ l, 0 ≤ w l) : 0 ≤ total R D o U V w x :=
  sum_nonneg fun _ _ => site_nn hw

theorem site_lift (hw : ∀ l, 0 ≤ w l) {u : Box n}
    (hu : u ∈ box (coarseRadius R D) (parent k n x)) :
    linkPart R (parent k n o) (kernelPart U V) u + linkPart R (parent k n o) w u ≤
      total R D o U V w x := by
  have ha : anchor k n u ∈ box (fineRadius k R D) x := by
    refine CoverBox.mono (reach_ge _ _) x (preimage_box ?_)
    rwa [parent_anchor]
  refine le_trans ?_ (single_le_sum (fun _ _ => site_nn hw) ha)
  unfold site
  rw [parent_anchor]
  exact le_add_of_nonneg_left (facePart_nn ..)

theorem local_total (hw : ∀ l, 0 ≤ w l) (hn : Size k R D n) :
    Local k R D o x U V (Real.sqrt (total R D o U V w x)) := by
  refine ⟨Real.sqrt_nonneg _,hn,?_,?_⟩
  · intro y hy i j h
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ (single_le_sum (fun _ _ => site_nn hw) hy)
    exact (face_le U h).trans (le_add_of_nonneg_right
      (add_nonneg (linkPart_nn _ (fun _ => sq_nonneg _) _) (linkPart_nn _ hw _)))
  · intro u hu i hi
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ (site_lift hw hu)
    exact (link_le (w := kernelPart U V) (fun _ => sq_nonneg _) hi).trans
      (le_add_of_nonneg_right (linkPart_nn _ hw _))

def overlapPrice (k R D : ℕ) : ℝ := (2*(fineRadius k R D:ℝ)+1)^4 * (2*(k:ℝ)+1)^4

theorem total_le (R D : ℕ) (o : Box (dilate k n)) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (hw : ∀ l, 0 ≤ w l) :
    ∑ x, total R D o U V w x ≤ overlapPrice k R D *
      (energy (faceSet R o) U + linkNoise U V (links R (parent k n o)) +
        ∑ l ∈ links R (parent k n o), w l) := by
  refine (overlap _ (fun _ => site_nn hw)).trans ?_
  unfold site overlapPrice
  rw [sum_add_distrib,sum_add_distrib,sum_parent k (linkPart _ _ _),sum_parent k (linkPart _ _ _),
    sum_kernel,sum_links,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_assoc, mul_add, mul_add _ (linkNoise ..)]
  exact add_le_add (le_mul_of_one_le_left (CellGauge.energy_nn _ _)
    (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))) le_rfl

def forwardPrice (k R D : ℕ) := 16 * (4 * drawPrice k R D)^2 * overlapPrice k R D

def reversePrice (k R D : ℕ) := 4 * (massPrice k R D)^2 * overlapPrice k R D

theorem forward (o : Box (dilate k n)) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (hn : Size k R D n) :
    energy (faceSet R (parent k n o)) V ≤ forwardPrice k R D *
      (energy (faceSet R o) U + linkNoise U V (links R (parent k n o))) := by
  let p := parent k n o
  have hw : ∀ l, 0 ≤ (0 : Field (Box n) ℝ) l := fun _ => le_rfl
  have h (x : Box (dilate k n)) : facePart R p V (parent k n x) ≤
      16 * (4 * drawPrice k R D)^2 * total R D o U V 0 x := by
    let a := (4 * drawPrice k R D)^2 * total R D o U V 0 x
    have hh (i j : Axis) : charge (faceSet R p) V (parent k n x) i j ≤ a := by
      unfold charge
      split
      next hs =>
        have hu := (local_total (x := x) (U := U) (V := V) (o := o) hw hn).propagate i j hs
        refine (pow_le_pow_left₀ (front_nn ..) hu 2).trans_eq ?_
        rw [mul_pow,Real.sq_sqrt (total_nn hw)]
      · exact mul_nonneg (sq_nonneg _) (total_nn hw)
    refine (sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => hh i j))).trans_eq ?_
    simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,a]
    ring
  have h₁ := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_parent k (facePart R p V),← mul_sum] at h₁
  have h₂ := total_le R D o U V hw
  simp only [Pi.zero_apply,sum_const_zero,add_zero] at h₂
  unfold forwardPrice
  rw [mul_assoc]
  refine le_trans (le_mul_of_one_le_left (CellGauge.energy_nn _ _)
    (one_le_pow₀ (le_add_of_nonneg_left (by positivity) : 1 ≤ 2*(k:ℝ)+1) (n := 4))) ?_
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem reverse (hn : Size k R D n) (hf : Forest R D k o U) (V : Field (Box n) SU2) :
    mass R o U ≤ reversePrice k R D *
      (energy (faceSet R o) U + linkNoise U V (links R (parent k n o)) +
        mass R (parent k n o) V) := by
  have hw : ∀ l, 0 ≤ normPart V l := fun _ => sq_nonneg _
  have h (x : Box (dilate k n)) : linkPart R o (normPart U) x ≤
      4 * (massPrice k R D)^2 * total R D o U V (normPart V) x := by
    let a := (massPrice k R D)^2 * total R D o U V (normPart V) x
    have hh (i : Axis) : (if linkSet R o x i then normPart U (x,i) else 0) ≤ a := by
      split
      next hs =>
        have hu := (local_total (x := x) (U := U) (V := V) (o := o) hw hn).recover hf
          (fun u hu i hi => Real.le_sqrt_of_sq_le ((link_le hw hi).trans
            ((le_add_of_nonneg_left (linkPart_nn _ (fun _ => sq_nonneg _) _)).trans
              (site_lift hw hu)))) hs
        refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq ?_
        rw [mul_pow,Real.sq_sqrt (total_nn hw)]
      · exact mul_nonneg (sq_nonneg _) (total_nn hw)
    refine (sum_le_sum (s := univ) (fun i _ => hh i)).trans_eq ?_
    simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,a]
    ring
  have h₁ := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_links,← mul_sum] at h₁
  unfold reversePrice
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left (total_le R D o U V hw) (by positivity))

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube
