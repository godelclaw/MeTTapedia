import Mettapedia.Combinatorics.WitnessRigidity.BalancedCubeNorm

/-!
# Realizing a single tree simultaneously in every disagreement class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
open Finset JointTest FairCube BalanceTree RootPacking
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {k : ℕ} {d : Vertex I → I}
    {T : Vertex I → Finset (Vec I)}

abbrev Requests (d : Vertex I → I) := Σ z : Vertex I, Half (d z)

def request (d : Vertex I → I) (r : Requests d) := (d r.1,r.1.val,r.2.val)

theorem minimum (d : Vertex I → I) :
    Fintype.card (Requests d) = Fintype.card (Window I) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [BalanceTree.count]
  unfold Requests
  rw [Fintype.card_sigma,sum_mul]
  simp only [half_count,sum_const,card_univ,smul_eq_mul,vertex_count]

theorem one (w : Table I) (i : I) (x : Vec I) :
    ∑ y, |w x y - w (FairCube.flip i x) (FairCube.flip i y)| =
      ∑ y : Half i, defect w i x y.val := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [← half_sum _ _ (flip_right w i x)]
  simp only [identity,sum_add_distrib,two_mul]
  have h := Equiv.sum_comp (toggle i) (fun y => |w x y - w (FairCube.flip i x) (FairCube.flip i y)|)
  simpa only [show ∀ y, toggle i y = FairCube.flip i y from fun _ => rfl,twice] using
    congrArg ((∑ y, |w x y - w (FairCube.flip i x) (FairCube.flip i y)|) + ·) h.symm

theorem measure (w : Table I) (d : Vertex I → I) :
    score (request d) w = ∑ a, energy d (slice w a) := by
  simp only [score,request,Fintype.sum_sigma,energy]
  rw [sum_comm (f := fun a z => |delta d (slice w a) z|)]
  apply sum_congr rfl
  intro z _
  rw [← one]
  simp only [delta,slice,diff_flip]
  exact (sum_translate z.val (fun y =>
    |w z.val y - w (FairCube.flip (d z) z.val) (FairCube.flip (d z) y)|)).symm

def pin (w : Table I) := noise (orbit w)

theorem Expansion.pinned_table (h : Expansion k d T) (w : Table I) :
    distance w (pin w) ≤ k * score (request d) w := by
  rw [measure,mul_sum]
  have he : distance w (pin w) = ∑ a, ∑ x, |slice w a x - slice w a blank| := by
    have hh := reindex (fun x y => |w x y - pin w x y|)
    simpa only [distance,pin,orbit,noise,cancel,slice,blank_left] using hh.symm
  rw [he]
  exact sum_le_sum fun _ _ => h.pinned _

theorem Expansion.mean_table (h : Expansion k d T)
    (hk : 2 * k ≤ Fintype.card (Vec I)) (w : Table I) :
    size I * distance w (balance w) ≤ 2 * k * (size I - k) * score (request d) w := by
  rw [measure,split_distance,mul_sum,mul_sum]
  exact sum_le_sum fun _ _ => h.mean hk _

end

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
