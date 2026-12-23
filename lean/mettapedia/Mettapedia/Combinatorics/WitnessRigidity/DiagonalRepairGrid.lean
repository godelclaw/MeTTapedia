import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairRatio

/-!
# The lattice of possible coefficients at a fixed list length
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
variable {u : ℝ} {p q : World n → ℝ} {m : ℕ}

def entries (n : ℕ) := denom n + 3

theorem entries_pos (n : ℕ) : 0 < entries n := by unfold entries; omega

theorem clear (n : ℕ) : (entries n : ℝ) * step n = 1 := by
  simpa [entries] using total n

theorem entries_exact (n : ℕ) : entries n = 3*2^(n+1) := by
  have hh : 0 < 2^(n+1) := by positivity
  unfold entries denom
  omega

theorem source_counts (n : ℕ) (b : Bool) : Counts (entries n) (source n b) := by
  rintro ⟨l,c,x⟩
  by_cases hl : l = 0
  · subst l
    exact ⟨1,by rw [low_source,clear,Nat.cast_one]⟩
  rw [top_source _ _ hl]
  split
  · exact ⟨2^l.val,by rw [mul_left_comm,clear,mul_one]; push_cast; rfl⟩
  exact ⟨0,by simp⟩

theorem keep_counts {j : ℕ} (ht : (m:ℝ) * t = j)
    {k : ℕ} (hk : (m:ℝ) * step n = k) (hle : j ≤ k) (b : Bool) : Counts m (keep n b t) := by
  rintro ⟨l,c,x⟩
  by_cases hl : l = 0
  · subst l
    rw [low_keep]
    split
    · exact ⟨k,hk⟩
    exact ⟨k-j,by rw [mul_sub,hk,ht,Nat.cast_sub hle]⟩
  rw [top_keep _ _ hl]
  split
  · exact ⟨2^l.val * j,by rw [mul_left_comm,ht]; push_cast; rfl⟩
  exact ⟨0,by simp⟩

theorem coefficient (hr : Counts m r) (hs : Counts m s) (h : Shape r s t) :
    ∃ z : ℤ, (m:ℝ) * t = z := by
  obtain ⟨x,hx⟩ := hr (0,false,0)
  obtain ⟨y,hy⟩ := hs (0,false,0)
  have he := h 0 false 0
  simp [change] at he
  refine ⟨x-y,?_⟩
  rw [← he,mul_sub,hx,hy]
  push_cast
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
