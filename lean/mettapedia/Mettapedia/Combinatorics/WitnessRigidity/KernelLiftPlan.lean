import Mettapedia.Combinatorics.WitnessRigidity.ConditionalGridEquality

/-!
# Transport with a prescribed conditional plan in each cell
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelLift
open Finset JointTest LinearBudget
open scoped Classical

variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

noncomputable section

variable {P : I → ℝ} {Q : J → ℝ} {w : I × J → ℝ}
variable {p : X → ℝ} {q : Y → ℝ} {f : X × Y → ℝ}
variable {r : I → X → ℝ} {s : J → Y → ℝ}
variable {K : I × J → X × Y → ℝ}

/-- Each component sees only its own index in the marginal. Inside
a cell an arbitrary coupling of these two conditionals is allowed. -/
def Local (r : I → X → ℝ) (s : J → Y → ℝ) (K : I × J → X × Y → ℝ) :=
  ∀ i j, Joint (r i) (s j) (K (i,j))

def product (r : I → X → ℝ) (s : J → Y → ℝ) (ij : I × J) (xy : X × Y) :=
  r ij.1 xy.1 * s ij.2 xy.2

omit [Fintype I] [Fintype J] in
theorem product_local (hr : ∀ i, Law (r i)) (hs : ∀ j, Law (s j)) : Local r s (product r s) :=
  fun i j => independent (hr i) (hs j)

theorem Local.combine (hk : Local r s K) (hw : Joint P Q w) :
    Joint (push r P) (push s Q) (push K w) := by
  refine ⟨fun z => sum_nonneg fun a _ => mul_nonneg (hw.nn _) ((hk a.1 a.2).nn z),?_,?_⟩
  · intro x
    unfold push
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine Eq.trans ?_ (hw.left (fun i => r i x))
    exact sum_congr rfl fun ⟨i,j⟩ _ =>
      congrArg (w (i,j) * ·) ((hk i j).row x)
  · intro y
    unfold push
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine Eq.trans ?_ (hw.right (fun j => s j y))
    exact sum_congr rfl fun ⟨i,j⟩ _ =>
      congrArg (w (i,j) * ·) ((hk i j).col y)

theorem push_law (hp : Law P) (hr : ∀ i, Law (r i)) : Law (push r P) := by
  refine ⟨fun x => sum_nonneg fun i _ => mul_nonneg (hp.nn i) ((hr i).nn x),?_⟩
  unfold push
  rw [sum_comm]
  simp [← mul_sum,fun i => (hr i).total,hp.total]

theorem point_law (i : I) : Law (point i) := by
  refine ⟨fun x => ?_,by simp [point]⟩
  unfold point
  split <;> norm_num

def read (a : X → I) (x : X) := point (a x)

def record (a : X → I) (b : Y → J) (z : X × Y) := point (a z.1,b z.2)

omit [Fintype X] [Fintype Y] in
theorem record_local (a : X → I) (b : Y → J) : Local (read a) (read b) (record a b) := by
  intro x y
  have he : record a b (x,y) = product (read a) (read b) (x,y) := by
    funext z
    simp [record,product,read,point,Prod.ext_iff]
    split_ifs <;> grind
  rw [he]
  exact independent (point_law _) (point_law _)

omit [Fintype X] [Fintype Y] in
theorem record_pull (a : X → I) (b : Y → J) (g : I × J → ℝ) :
    pull (record a b) g = fun z => g (a z.1,b z.2) :=
  funext fun _ => at_point _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
