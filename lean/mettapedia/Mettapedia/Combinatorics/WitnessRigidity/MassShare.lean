import Mettapedia.Combinatorics.WitnessRigidity.MassBalanced

/-!
# Equal shares of a unit per output
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {I Y : Type*} [Fintype I]

def cell (f : I → Y) (y : Y) := univ.filter (fun x => f x = y)
def share (f : I → Y) (i : I) := (1:ℚ) / #(cell f (f i))

theorem member (f : I → Y) (i : I) : i ∈ cell f (f i) :=
  mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem share_pos (f : I → Y) (i : I) : 0 < share f i := by
  have v := card_pos.mpr (show (cell f (f i)).Nonempty from ⟨i,member f i⟩)
  unfold share
  positivity

theorem share_max (f : I → Y) (i : I) : share f i ≤ 1 := by
  have v := card_pos.mpr (show (cell f (f i)).Nonempty from ⟨i,member f i⟩)
  exact div_le_one_of_le₀ (by exact_mod_cast v) (Nat.cast_nonneg _)

theorem share_min (f : I → Y) {k : ℕ} (a : ∀ y, #(cell f y) ≤ k) (i : I) :
    1 ≤ (k:ℚ) * share f i := by
  have v := card_pos.mpr (show (cell f (f i)).Nonempty from ⟨i,member f i⟩)
  unfold share
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast a (f i)

theorem total (f : I → Y) (y : Y) (e : y ∈ univ.image f) :
    ∑ i ∈ cell f y, share f i = 1 := by
  have v : #(cell f y) ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact (card_pos.mpr ⟨i,member f i⟩).ne'
  calc
    _ = ∑ _i ∈ cell f y, (1:ℚ) / #(cell f y) :=
      sum_congr rfl fun i h => by rw [share,(mem_filter.mp h).2]
    _ = 1 := by
      rw [sum_const,nsmul_eq_mul,one_div,mul_inv_cancel₀ (by exact_mod_cast v)]

theorem exhaust (f : I → Y) : Budget f (share f) := by
  intro y
  by_cases a : y ∈ univ.image f
  · exact (total f y a).le
  have t : cell f y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i j
    exact a (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp j).2⟩)
  change ∑ i ∈ cell f y, _ ≤ _
  rw [t,sum_empty]
  exact zero_le_one

theorem mass (f : I → Y) : ∑ i, share f i = #(univ.image f) := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image f)
    (g := f) (fun i j => mem_image_of_mem f j)]
  calc
    _ = ∑ _y ∈ univ.image f, (1:ℚ) := sum_congr rfl (total f)
    _ = _ := by simp

theorem enough {k : ℕ} (f : Point k → Y) {m : ℚ} (u : 0 ≤ m)
    (a : ∀ i, m ≤ 2 * share f i) (b : ∀ i, 2 * share f i ≤ 3 * m)
    (c : 3^k * m ≤ (#(univ.image f) : ℚ)) :
    Returns (share f) (3^k * m) := balanced u a b (by rw [mass];exact c)

theorem six (f : Point 2 → Y) (u : 6 ≤ #(univ.image f))
    (p : ∀ y, #(cell f y) ≤ 3) : Returns (share f) 6 := by
  rw [show (6:ℚ) = 3^2 * (2/3:ℚ) by norm_num]
  apply enough _ (by norm_num)
  · intro i
    have e := share_min f p i
    norm_num at e
    linarith
  · intro i; linarith [share_max f i]
  rw [show (3:ℚ)^2 * (2/3) = 6 by norm_num]
  exact Nat.cast_le.mpr u

end Mettapedia.Combinatorics.WitnessRigidity.Mass
