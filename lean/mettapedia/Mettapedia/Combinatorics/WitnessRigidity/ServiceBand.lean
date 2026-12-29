import Mettapedia.Combinatorics.WitnessRigidity.ServiceLevel

/-!
# Joining a price level to a residual profile
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {a b u : Finset X} {v : Finset Z} {k l : ℚ}

structure Band (d : X → Y) (s : Z → Y) (a : Finset X) (v : Finset Z) (k : ℚ) where
  r : X → ℚ
  w : Z → ℚ
  request : ∀ x ∈ a, 0 < r x ∧ r x ≤ k
  supply : ∀ z ∈ v, 0 ≤ w z ∧ w z ≤ k
  order : ∀ x ∈ a, ∀ z ∈ v, d x ≤ s z → r x ≤ w z
  cover : ∀ u ⊆ a, (u.card : ℚ) ≤ ∑ z ∈ localSet d s v u, w z
  balance : ∀ f : ℚ → ℚ, (∑ x ∈ a, f (r x)) = ∑ z ∈ v, w z * f (w z)

def patch (b : Finset X) (l : ℚ) (r : X → ℚ) (x : X) := if x ∈ b then l else r x

theorem patch_sum (a b : Finset X) (l : ℚ) (r : X → ℚ) (f : ℚ → ℚ) :
    (∑ x ∈ a, f (patch b l r x)) =
      (a ∩ b).card*f l + ∑ x ∈ a \ b, f (r x) := by
  rw [← sum_inter_add_sum_sdiff a b (fun x => f (patch b l r x))]
  congr 1
  · rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    simp [patch,(mem_inter.mp hx).2]
  apply sum_congr rfl
  intro x hx
  simp [patch,(mem_sdiff.mp hx).2]

theorem patch_cover (h : Level d s a v b l)
    (t : Band d s (a \ b) (v \ localSet d s v b) l) (hu : u ⊆ a) :
    (u.card : ℚ) ≤ ∑ z ∈ localSet d s v u, patch (localSet d s v b) l t.w z := by
  let c := localSet d s v b
  let m := localSet d s v u
  have hc : localSet d s v (u ∩ b) ⊆ m ∩ c := by
    intro z hz
    obtain ⟨hz,hv⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨grow inter_subset_left hz,hv⟩,
      mem_inter.mpr ⟨grow inter_subset_right hz,hv⟩⟩
  have hb : ((u ∩ b).card : ℚ) ≤ (m ∩ c).card*l := by
    rw [mul_comm]
    apply (h.bound _ (inter_subset_left.trans hu)).trans
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hc)) h.pos.le
  have hd : localSet d s (v \ c) (u \ b) ⊆ m \ c := by
    intro z hz
    obtain ⟨hz,hv⟩ := mem_inter.mp hz
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨grow sdiff_subset hz,(mem_sdiff.mp hv).1⟩,
      (mem_sdiff.mp hv).2⟩
  have he : ((u \ b).card : ℚ) ≤ ∑ z ∈ m \ c, t.w z := by
    apply (t.cover _ (sdiff_subset_sdiff hu (Subset.refl b))).trans
    apply sum_le_sum_of_subset_of_nonneg hd
    intro z hz _
    obtain ⟨hm,hz⟩ := mem_sdiff.mp hz
    exact (t.supply _ (mem_sdiff.mpr ⟨(mem_inter.mp hm).2,hz⟩)).1
  rw [← card_inter_add_card_sdiff u b,Nat.cast_add]
  exact (add_le_add hb he).trans_eq (patch_sum m c l t.w id).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
