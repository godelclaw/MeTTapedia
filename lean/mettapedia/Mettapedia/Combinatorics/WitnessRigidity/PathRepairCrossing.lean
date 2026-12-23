import Mettapedia.Combinatorics.WitnessRigidity.PathRepairBarrier

/-!
# Any history must pay one more unit than the static distance
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
variable {n b i : ℕ} {x y z : Clock}


theorem Below.next (hx : Below (n+1) x) (h : Near (n+1+1) x y)
    (ha : bill (n+1+1) x ≤ radius (n+1+1)) (hb : bill (n+1+1) y ≤ radius (n+1+1)) :
    Below (n+1) y := by
  rcases hx with hx | ⟨hx,hd⟩
  · exact entry h hx ha hb
  rcases lt_trichotomy (y (n+1+1)) (target (n+1+1)) with hl | he | hu
  · exact Or.inl hl
  · have ht := hx.trans he.symm
    have hh := frozen h ht ((saturated hx ha).trans (saturated he hb).symm)
    exact Or.inr ⟨he,by unfold drift at *; rw [← ht,← hh]; exact hd⟩
  exfalso
  obtain ⟨i,hi,_,h⟩ := h
  have hi' : i = n+1+1 := by
    by_contra hn
    have hh := h (n+1+1) le_rfl (Ne.symm hn)
    omega
  subst i
  have hs := saturated hx ha
  have hc (j) (hj : j ≤ n+1) := h j (by omega) (by omega)
  rw [bill_next,congr_bill hc,hc (n+1) le_rfl] at hs
  rw [bill_next] at hb
  unfold drift at hd
  rw [hc (n+1) le_rfl] at hd
  change x (n+1+1) = target (n+1+1) at hx
  change target (n+1+1) < y (n+1+1) at hu
  omega

theorem crossing {h : ℕ} (hn : 2 ≤ n) (p : ℕ → Clock)
    (hs : p 0 n = 0) (he : 2^n ≤ p h n)
    (hm : ∀ i < h, Near n (p i) (p (i+1))) :
    ∃ i ≤ h, radius n < bill n (p i) := by
  by_contra! hh
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hd (i) (hi : i ≤ h) : Below (n+1) (p i) := by
    induction i with
    | zero => exact Or.inl (hs.trans_lt (positive (by omega)))
    | succ i ih => exact (ih (by omega)).next (hm i hi) (hh i (by omega)) (hh _ hi)
  have ht := (target_bound (n+1+1)).2.trans_le he
  rcases hd h le_rfl with h | h
  · exact ht.not_ge h.le
  exact ht.ne h.1.symm

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
