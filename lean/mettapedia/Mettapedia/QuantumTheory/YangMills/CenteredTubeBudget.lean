import Mettapedia.QuantumTheory.YangMills.CenteredTileRestriction
import Mettapedia.QuantumTheory.YangMills.CenteredTubePaths
import Mettapedia.QuantumTheory.YangMills.CenteredTubeEnergy

/-!
# Energy propagation on tubes with free exterior draws

The initial extension uses all eight reflected sheets. Subsequently
only the original internal links are prescribed. Filling every other
link with a maximizer of the actual kernel costs zero and need not
restore the reflected configuration.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge.Tube.Atlas

open CenteredConnectors CenteredWords CenteredTileBound
open CenteredTileBound.Exchange (linkNoise faces scales scales_one scales_ratio
  ratio budget_upper budget_lower noisePrice price_pos)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonForwardNoise (square square_nonneg)

variable {d i j : Axis} {n m : Axis → ℕ} {L : Type} {S : Seams n} {k : ℕ}
  {C : Atlas d S L m} {U : Field (Box n) SU2} {W : Fields L m}

theorem reflected_records (C : Atlas d S L m) (U : Field (Box n) SU2) :
    C.Records U (C.reflect U) := by
  intro x i hi
  rw [reflect_eq]
  exact ite_eq_right hi

theorem Records.face_le (hr : C.Records U W) (x : Box n) (i j : Axis) :
    charge (Seams.inside S) U x i j ≤
      (front (W (C.chart (straight d,x)).1) (C.chart (straight d,x)).2 i j)^2 := by
  by_cases hij : i = j
  · subst j; simp [same_axis,charge]
  rw [charge]
  split
  · next h =>
      have hi := hr (x+unit n j) i (mt (C.flat x i j hij).mp h.1)
      have hj := hr (x+unit n i) j (mt (C.flat x j i (Ne.symm hij)).mp h.2)
      rw [C.ahead h.2] at hi
      rw [C.ahead h.1] at hj
      rw [two_paths,two_paths,hr x i h.1,hr x j h.2,hi,hj]
  · exact sq_nonneg _

variable [Fintype L] [∀ i, NeZero (n i)] [∀ i, NeZero (m i)]

def total (k : ℕ) (W : Fields L m) :=
  ∑ l, Exchange.budget k (scales k) (W l) univ

theorem upper (k : ℕ) (C : Atlas d S L m) (U : Field (Box n) SU2) :
    total k (C.reflect U) ≤ 8 * energy (Seams.inside S) U := by
  rw [← C.reflected_energy]
  exact sum_le_sum fun l _ => budget_upper _ _ _ _

theorem Records.lower (hr : C.Records U W) (k : ℕ) :
    ratio (scales k) * energy (Seams.inside S) U ≤ total k W := by
  let f (z : L × Box m) := ∑ i, ∑ j, (front (W z.1) z.2 i j)^2
  have he : energy (Seams.inside S) U ≤ ∑ z, f z := by
    rw [← Equiv.sum_comp C.chart,Fintype.sum_prod_type]
    refine le_trans ?_ (single_le_sum (f := fun q => ∑ x, f (C.chart (q,x)))
      (fun q _ => sum_nonneg fun x _ => sum_nonneg fun i _ =>
        sum_nonneg fun j _ => sq_nonneg _) (mem_univ (straight d)))
    exact sum_le_sum fun x _ => sum_le_sum fun i _ => sum_le_sum fun j _ => hr.face_le x i j
  rw [Fintype.sum_prod_type] at he
  refine (mul_le_mul_of_nonneg_left he (scales_ratio k).le).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  have hu : faces (W l) univ 2 = ∑ y, f (l,y) := Exchange.reorder _ _
  rw [← hu]
  exact budget_lower _ _ _ (scales_one k) k

variable {F : Field (Box (dilate k n)) SU2} {G : Fields L (dilate k m)}

def active (C : Atlas d S L m) (l : L) : Finset (Box m × Axis) :=
  univ.filter fun e => let w := C.chart.symm (l,e.1)
                       w.1 = straight d ∧ ¬S w.2 e.2

def values (C : Atlas d S L m) (V : Field (Box n) SU2) (l : L) : Field (Box m) SU2 :=
  fun e => V ((C.chart.symm (l,e.1)).2,e.2)

def fill (C : Atlas d S L m) (k : ℕ) (G : Fields L (dilate k m))
    (V : Field (Box n) SU2) : Fields L m :=
  fun l => Exchange.polarFill (G l) (C.active l) (C.values V l)

omit [Fintype L] [∀ i, NeZero (n i)] in
theorem fill_records (C : Atlas d S L m) (k : ℕ) (G : Fields L (dilate k m))
    (V : Field (Box n) SU2) : C.Records V (C.fill k G V) := by
  intro x i hi
  rw [fill,Exchange.polarFill_on _ _ _ _ (by simp [active,hi])]
  simp [values]

theorem Records.cost (hr : (C.lift k).Records F G) (V : Field (Box n) SU2) :
    ∑ l, Exchange.patchNoise k m (G l) (C.fill k G V l) univ ≤ linkNoise F V univ := by
  let f (z : L × Box m) := ∑ i, if (z.2,i) ∈ C.active z.1 then
    square ((rectangle k m).center (G z.1) (z.2,i)) (C.values V z.1 (z.2,i)) else 0
  have h₁ : ∑ l, Exchange.patchNoise k m (G l) (C.fill k G V l) univ ≤ ∑ z, f z := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun l _ => ?_
    rw [fill,Exchange.polarFill_cost]
    have he : linkNoise (G l) (C.values V l) (C.active l) = ∑ y, f (l,y) := by
      unfold linkNoise
      have hf : univ.filter (· ∈ C.active l) = C.active l := by simp
      conv => lhs; arg 1; rw [← hf]
      rw [sum_filter,Fintype.sum_prod_type]
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => square_nonneg _ _)
  refine h₁.trans ?_
  rw [← Equiv.sum_comp C.chart,Fintype.sum_prod_type,linkNoise,Fintype.sum_prod_type]
  have hz (q : Sheet d) (_ : q ∈ (univ : Finset (Sheet d))) (hq : q ≠ straight d) :
      ∑ x, f (C.chart (q,x)) = 0 := by simp [f,active,hq]
  rw [sum_eq_single_of_mem (straight d) (mem_univ _) hz]
  refine sum_le_sum fun x _ => sum_le_sum fun i _ => ?_
  by_cases h : S x i
  · simpa [active,h] using square_nonneg ((rectangle k n).center F (x,i)) (V (x,i))
  · simp [values,active,h,hr.center h]

/-- The auxiliary budget is spent only at prescribed links. -/
theorem Records.transfer (hr : (C.lift k).Records F G) (hk : 1 ≤ k)
    (V : Field (Box n) SU2) :
    total k (C.fill k G V) ≤ total k G + noisePrice k * linkNoise F V univ := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hr.cost V)
    (price_pos k).le))
  rw [total,total,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  have he := Exchange.budget_step (scales k) (scales k) (C.fill k G V l) univ
    (G l) univ hk (Exchange.scales_small k) (Exchange.follows_self _) (Exchange.scales_radius hk)
    (fun _ _ => subset_univ _)
  exact (le_add_of_nonneg_right (Exchange.saving_nn ..)).trans he
/-- Least curvature budget on extensions, with no constraint on the
other sheets or the fold links. -/
def reserve (C : Atlas d S L m) (k : ℕ) (U : Field (Box n) SU2) :=
  ⨅ w : {W : Fields L m // C.Records U W}, total k w.val

theorem reserve_lower (C : Atlas d S L m) (k : ℕ) (U : Field (Box n) SU2) :
    ratio (scales k) * energy (Seams.inside S) U ≤ C.reserve k U := by
  let _ : Nonempty {W : Fields L m // C.Records U W} := ⟨_,C.reflected_records U⟩
  exact le_ciInf fun w => w.property.lower k

theorem Records.bound (hr : C.Records U W) (k : ℕ) :
    C.reserve k U ≤ total k W := by
  apply ciInf_le (f := fun w : {W : Fields L m // C.Records U W} => total k w.val)
    _ (⟨W,hr⟩ : {W : Fields L m // C.Records U W})
  refine ⟨ratio (scales k) * energy (Seams.inside S) U, ?_⟩
  rintro _ ⟨w,rfl⟩
  exact w.property.lower k

theorem reserve_upper (C : Atlas d S L m) (k : ℕ) (U : Field (Box n) SU2) :
    C.reserve k U ≤ 8 * energy (Seams.inside S) U :=
  ((C.reflected_records U).bound k).trans (C.upper k U)

theorem reserve_step (C : Atlas d S L m) (hk : 1 ≤ k)
    (F : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2) :
    C.reserve k V ≤ (C.lift k).reserve k F + noisePrice k * linkNoise F V univ := by
  let _ : Nonempty {G : Fields L (dilate k m) // (C.lift k).Records F G} :=
    ⟨_,(C.lift k).reflected_records F⟩
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun w => sub_le_iff_le_add.mpr ?_
  exact ((C.fill_records k w.val V).bound k).trans (w.property.transfer hk V)

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge.Tube.Atlas
