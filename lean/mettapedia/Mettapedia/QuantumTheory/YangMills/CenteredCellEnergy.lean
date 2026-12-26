import Mettapedia.QuantumTheory.YangMills.CenteredCellLift

/-!
# Curvature of a copied field

Inside a tile the copy has identity links. At a seam it has the
corresponding coarse link in every transverse position. A mask of
coarse plaquettes is pulled back by keeping all internal squares and
using the mask only on the double seams. In particular one may discard
every square carrying curvature of the terminal field.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords CenteredTileBound
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion)

variable {n : Axis → ℕ} {k : ℕ}

theorem two_paths (V : Field (Box n) SU2) (x : Box n) (i j : Axis) :
    front V x i j =
      gap (V (x,i) * V (x + unit n i,j)) (V (x,j) * V (x + unit n j,i)) := by
  rw [front,← unit_rect]
  simp only [rect,run,lengthVec,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    add_zero,mul_one,CenteredWords.read,delta,Bool.false_eq_true,ite_false]

theorem same_axis (V : Field (Box n) SU2) (x : Box n) (i : Axis) :
    front V x i i = 0 := by simp [two_paths,gap]

variable [∀ i, NeZero (n i)]

def splitCell (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    Box (dilate k n) ≃ Box n × ↥(tile k) :=
  (Equiv.ofBijective _ (point_bij (n := n) k)).symm

theorem split_point (x : Box n) {z : Site} (hz : z ∈ tile k) :
    splitCell k n (point k n x z) = (x,⟨z,hz⟩) :=
  (Equiv.ofBijective _ (point_bij (n := n) k)).symm_apply_apply (x,⟨z,hz⟩)

def copy (k : ℕ) (V : Field (Box n) SU2) : Field (Box (dilate k n)) SU2 :=
  fun l => replica k V (splitCell k n l.1).1 (splitCell k n l.1).2 l.2

theorem copy_point (V : Field (Box n) SU2) (x : Box n) {z : Site} (hz : z ∈ tile k)
    (i : Axis) :
    copy k V (point k n x z,i) = replica k V x z i := by
  simp only [copy,split_point x hz]

theorem copy_rooted (V : Field (Box n) SU2) (k : ℕ) (r : Box n → Rank) :
    Rooted k r (copy k V) := by
  intro x z hz i hi _
  rw [copy_point V x hz,replica,ite_eq_right hi.ne]

theorem adjacent (V : Field (Box n) SU2) (x : Box n) {z : Site} (hz : z ∈ tile k)
    {i j : Axis} (h : j ≠ i) :
    copy k V (point k n x z + unit _ i,j) =
      replica k V (if z i = k then x + unit n i else x) z j := by
  rcases (mem_tile.mp hz i).2.eq_or_lt with hi|hi
  · rw [next_cell x z i hi,copy_point V _ (seam_mem hz i),ite_eq_left hi]
    simp [replica,seam,h]
  · rw [← point_step,copy_point V _ (in_tile hz hi),ite_eq_right hi.ne]
    simp [replica,basis,h]

theorem copy_front (V : Field (Box n) SU2) (x : Box n) {z : Site} (hz : z ∈ tile k)
    (i j : Axis) :
    front (copy k V) (point k n x z) i j =
      if z i = k ∧ z j = k then front V x i j else 0 := by
  by_cases h : j = i
  · subst j
    simp [same_axis]
  rw [two_paths,copy_point V x hz,copy_point V x hz,adjacent V x hz h,adjacent V x hz (Ne.symm h)]
  by_cases hi : z i = k <;> by_cases hj : z j = k <;>
    simp [replica,hi,hj,two_paths,gap]

theorem main_copy (V : Field (Box n) SU2) (k : ℕ) : mainLink k (copy k V) = V := by
  funext ⟨x,i⟩
  have hc : central k i ∈ tile k := by
    refine mem_tile.mpr fun j => ?_
    by_cases hj : j = i <;> simp [central,hj]
  rw [mainLink,copy_point V _ hc]
  simp [replica,central]

theorem center_copy (V : Field (Box n) SU2) (k : ℕ) (l : Box n × Axis) :
    (rectangle k n).center (copy k V) l = quaternion (V l) := by
  have h : Control k (copy k V) (fun _ => 0) := by
    intro x z hz i j hj
    exact le_of_eq ((copy_front V x hz i j).trans (ite_eq_right fun e => hj.ne e.2))
  have he := (copy_rooted V k (fun _ => Equiv.refl _)).mean_gap h (fun _ => le_rfl) l.1 l.2
  simpa [main_copy,sub_eq_zero] using he

/-- Multiplicity of the intersection of any prescribed seams. -/
theorem seam_count (k : ℕ) (s : Finset Axis) :
    #{z ∈ tile k | ∀ i ∈ s, z i = (k:ℤ)} = (2*k+1)^(4-s.card) := by
  let c (i : Axis) := if i ∈ s then ({(k:ℤ)} : Finset ℤ) else Icc (-(k:ℤ)) k
  have he : {z ∈ tile k | ∀ i ∈ s, z i = (k:ℤ)} = Fintype.piFinset c := by
    ext z
    rw [mem_filter,mem_tile,Fintype.mem_piFinset]
    constructor
    · rintro ⟨hz,hs⟩ i
      by_cases hi : i ∈ s
      · simp [c,hi,hs i hi]
      · simp [c,hi,mem_Icc.mpr (hz i)]
    · intro hz
      constructor
      · intro i
        by_cases hi : i ∈ s
        · have e : z i = k := by simpa [c,hi] using hz i
          simp [e]
        · simpa [c,hi] using hz i
      · intro i hi
        simpa [c,hi] using hz i
  rw [he,Fintype.card_piFinset]
  have hv (i : Axis) : #(c i) = if i ∈ sᶜ then 2*k+1 else 1 := by
    by_cases hi : i ∈ s
    · simp [hi,c]
    · simp [hi,c,Int.card_Icc]
      omega
  simp_rw [hv]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,card_compl]
  rfl

abbrev Mask (n : Axis → ℕ) := Box n → Axis → Axis → Prop

def liftMask (k : ℕ) (S : Mask n) : Mask (dilate k n) :=
  fun y i j => let p := splitCell k n y
               (p.2.val i = k ∧ p.2.val j = k) → S p.1 i j

theorem lift_point (S : Mask n) (x : Box n) {z : Site} (hz : z ∈ tile k)
    (i j : Axis) :
    liftMask k S (point k n x z) i j ↔ ((z i = k ∧ z j = k) → S x i j) := by
  simp only [liftMask,split_point x hz]

def charge (S : Mask n) (V : Field (Box n) SU2) (x : Box n) (i j : Axis) :=
  if S x i j then (front V x i j)^2 else 0

def energy (S : Mask n) (V : Field (Box n) SU2) :=
  ∑ x, ∑ i, ∑ j, charge S V x i j

def mass (V W : Field (Box n) SU2) := ∑ x, ∑ i, gap (V (x,i)) (W (x,i))^2

omit [∀ i, NeZero (n i)] in
theorem charge_nn (S : Mask n) (V : Field (Box n) SU2) (x : Box n) (i j : Axis) :
    0 ≤ charge S V x i j := by unfold charge; split <;> positivity

theorem energy_nn (S : Mask n) (V : Field (Box n) SU2) : 0 ≤ energy S V :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => charge_nn ..

theorem mass_nn (V W : Field (Box n) SU2) : 0 ≤ mass V W :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem scale_face (k : ℕ) (S : Mask n) (V : Field (Box n) SU2)
    (x : Box n) (i j : Axis) :
    ∑ z ∈ tile k, charge (liftMask k S) (copy k V) (point k n x z) i j =
      (2*(k:ℝ)+1)^2 * charge S V x i j := by
  by_cases h : i = j
  · subst j
    simp [charge,same_axis]
  have he : ∀ z ∈ tile k, charge (liftMask k S) (copy k V) (point k n x z) i j =
      if ∀ a ∈ ({i,j} : Finset Axis), z a = k then charge S V x i j else 0 := by
    intro z hz
    by_cases hs : z i = k ∧ z j = k <;>
      simp [charge,lift_point S x hz,copy_front V x hz,hs]
  rw [sum_congr rfl he,← sum_filter,sum_const,nsmul_eq_mul,seam_count]
  simp [h]

theorem scale_energy (k : ℕ) (S : Mask n) (V : Field (Box n) SU2) :
    energy (liftMask k S) (copy k V) = (2*(k:ℝ)+1)^2 * energy S V := by
  rw [energy,energy,← cells k,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun j _ => scale_face k S V x i j

theorem scale_mass (k : ℕ) (V W : Field (Box n) SU2) :
    mass (copy k V) (copy k W) = (2*(k:ℝ)+1)^3 * mass V W := by
  rw [mass,mass,← cells k,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : ∀ z ∈ tile k, gap (copy k V (point k n x z,i)) (copy k W (point k n x z,i))^2 =
      if ∀ a ∈ ({i} : Finset Axis), z a = k then gap (V (x,i)) (W (x,i))^2 else 0 := by
    intro z hz
    rw [copy_point V x hz,copy_point W x hz]
    by_cases hi : z i = k <;> simp [replica,hi,gap]
  rw [sum_congr rfl he,← sum_filter,sum_const,nsmul_eq_mul,seam_count]
  simp

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
