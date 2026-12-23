import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairBottom

/-!
# Lifting a negative bottom by one unit never increases the error
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {B : ℕ} {u v w : DiagonalRepair.State n}
variable {m : ℕ} {f g : World n → ℕ} {p q : World n → ℝ}


theorem low (hk : 0 < k) (hx : x 0 < 0) (a c : Bool) (t : Fin 3) :
    inventory k (clip x) a ((0 : Level n),c,t) = step n := by
  have he := per_entry n hk
  rw [Nat.cast_mul] at he
  simp [inventory,stock,clip,max_eq_left hx.le,he]

theorem more (hk : 0 < k) (hf : Feasible k u)
    (he : Encodes (entries n*k) u x) (hx : x 0 < 0) :
    up k u ≤ realize n k (clip x) := by
  have hv := (inside hf he).valid hk
  have hd := dominates hk hf he
  have hs : (x 0:ℝ) < 0 := by exact_mod_cast hx
  have ht := size n hk
  constructor
  · apply can_add ht hf.fst hv.fst hd.1 (base_limit false)
    rintro ⟨l,a,t⟩ h
    simp [base] at h
    obtain ⟨rfl,rfl⟩ := h
    change _ < inventory k (clip x) false _
    rw [low hk hx]
    have hh := he 0 false t
    change _ * (u.1 _ - u.2 _) = (x 0:ℝ) at hh
    have hu := (hf.right (0,false,t)).2
    rw [low_source] at hu
    exact (sub_neg.mp (neg_of_mul_neg_right (hh.trans_lt hs) ht.le)).trans_le hu
  apply can_add ht hf.snd hv.snd hd.2 (base_limit true)
  rintro ⟨l,a,t⟩ h
  simp [base] at h
  obtain ⟨rfl,rfl⟩ := h
  change _ < inventory k (clip x) true _
  rw [low hk hx]
  have hh := he 0 true t
  change _ * (u.1 _ - u.2 _) = -(x 0:ℝ) at hh
  have hu := (hf.left (0,true,t)).2
  rw [low_source] at hu
  exact (sub_pos.mp (pos_of_mul_pos_right ((neg_pos.mpr hs).trans_eq hh.symm) ht.le)).trans_le hu

theorem ascend (hn : 0 < n) (hk : 0 < k) (hb : 6 ≤ B)
    (h : Legal k r u) (he : Encodes (entries n*k) u x) (hx : x 0 < 0) :
    Edit k r B u (up k u) := by
  have hv := (inside h.1 he).valid hk
  have hu := h.2
  rw [he.price] at hu
  exact insert_step hk h hv (more hk h.1 he hx) (up_reads hk he)
    ((up_bill hn hx (positive_above h.1 he (by decide) hn)).trans (Nat.cast_le.mp hu))
    ((base_count n).trans_le hb)

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
