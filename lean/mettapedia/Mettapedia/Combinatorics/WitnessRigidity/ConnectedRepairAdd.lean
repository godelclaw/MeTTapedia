import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairRealize

/-!
# Adding integral occurrences within fixed inventories
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {B : ℕ} {u v w : DiagonalRepair.State n}
variable {m : ℕ} {f g : World n → ℕ} {p q : World n → ℝ}


def add (m : ℕ) (p : World n → ℝ) (f : World n → ℕ) := fun z => p z + f z / (m:ℝ)

def insert (m : ℕ) (u : DiagonalRepair.State n) (f g : World n → ℕ) : DiagonalRepair.State n :=
  (add m u.1 f,add m u.2 g)

theorem scaled (hm : 0 < (m:ℝ)) (p : World n → ℝ) (f : World n → ℕ) (z : World n) :
    (m:ℝ)*add m p f z = m*p z + f z := by
  rw [add,mul_add,mul_div_cancel₀ _ hm.ne']

theorem add_counts (hm : 0 < (m:ℝ)) (hp : Counts m p) : Counts m (add m p f) := by
  intro z
  obtain ⟨a,ha⟩ := hp z
  exact ⟨a+f z,by rw [scaled hm,ha,Nat.cast_add]⟩

theorem can_add (hm : 0 < (m:ℝ)) (hp : Counts m p) (hq : Counts m q)
    (hu : p ≤ q) (hb : ∀ z, f z ≤ 1) (ha : ∀ z, f z = 1 → p z < q z) :
    add m p f ≤ q := by
  intro z
  rw [← mul_le_mul_iff_right₀ hm,scaled hm]
  have hl := mul_le_mul_of_nonneg_left (hu z) hm.le
  have hh (h : f z = 1) := mul_lt_mul_of_pos_left (ha z h) hm
  obtain ⟨a,he⟩ := hp z
  obtain ⟨b,hb'⟩ := hq z
  rw [he,hb'] at hl hh ⊢
  have ht : a ≤ b := Nat.cast_le.mp hl
  have hu' (h : f z = 1) : a < b := Nat.cast_lt.mp (hh h)
  have hh' := hb z
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  by_cases h : f z = 1
  · have := hu' h
    omega
  omega

theorem inserted_cost (hm : 0 < (m:ℝ)) (u : DiagonalRepair.State n) (f g : World n → ℕ) :
    cost m u (insert m u f g) = ↑(∑ z, (f z + g z)) := by
  rw [edits_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro z _
  simp only [edits,insert,add,sub_add_cancel_left,abs_neg,Nat.cast_add]
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),mul_add,
    mul_div_cancel₀ _ hm.ne',mul_div_cancel₀ _ hm.ne']

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
