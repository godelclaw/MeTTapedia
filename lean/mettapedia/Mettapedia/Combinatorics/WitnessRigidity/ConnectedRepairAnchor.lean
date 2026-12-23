import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairSuffix
import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairShift

/-!
# Every aligned suffix with at most one leading discrepancy is on a translated schedule
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
variable {a c e : ℤ}


def anchor (c e : ℤ) := node 0 c e 0

theorem starting (n : ℕ) :
    Path (n+2) (radius (n+2)+1) 0 (anchor 0 1) ∧
    Path (n+2) (radius (n+2)+1) 0 (anchor 1 2) := by
  have hh := schedule n
  have h₀ := from_schedule (lift (j := 0) hh (by decide) (by decide))
  have h₁ := from_schedule (lift (j := 1) hh (by decide) (by decide))
  have he : quarter 1 finish = anchor 1 2 := by
    funext j
    rcases j with _|_|j
    · rfl
    · rfl
    rw [boundary]
    rfl
  rw [left_end,first_join] at h₀
  rw [he] at h₁
  rw [show radius (n+2) = radius n+1 by unfold radius; omega]
  exact ⟨h₀,h₀.trans h₁⟩

theorem neg_anchor (c e : ℤ) : -anchor c e = anchor (-c) (-e) := by
  funext i
  rcases i with _|_|i <;> simp [anchor,node]

theorem short (n : ℕ) (h : room 0 c e) :
    Path (n+2) (radius (n+2)+1) 0 (anchor c e) := by
  obtain ⟨h₁,h₂⟩ := starting n
  have hh : (c = 0 ∧ e = 0) ∨ (c = 0 ∧ e = 1) ∨ (c = 0 ∧ e = -1) ∨
      (c = 1 ∧ e = 2) ∨ (c = -1 ∧ e = -2) := by unfold room at h; omega
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have he : anchor 0 0 = 0 := by
      funext i
      rcases i with _|_|i <;> simp [anchor,node]
    rw [he]
    exact wait ((clean _).1.trans_le (Nat.zero_le _))
  · exact h₁
  · simpa only [neg_anchor,neg_zero] using from_zero h₁
  · exact h₂
  simpa only [neg_anchor] using from_zero h₂

theorem translated (n : ℕ) (h : room a c e) :
    Path (n+2) (radius (n+2)+1) (line a) (node a c e 0) := by
  have he : line a + anchor (c-2*a) (e-4*a) = node a c e 0 := by
    funext i
    rcases i with _|_|i <;> simp only [anchor,node,Pi.add_apply,Pi.zero_apply,line,pow_add] <;> ring
  have hh : room 0 (c-2*a) (e-4*a) := by unfold room at *; omega
  have ht := offset a (short n hh)
  rwa [add_zero,he] at ht

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
