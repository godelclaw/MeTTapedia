import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairIsolated

/-!
# A pinned state exhausts the budget and has exact boundary links
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


theorem Pinned.costly (hp : Pinned n r x) (hi : i ≤ n) {s : ℤ}
    (hs : s.natAbs ≤ 1) (hne : s ≠ 0) : r < bill n (adjust x i s) := by
  by_contra! hh
  have he := hp.2 _ ⟨hp.1,hh,adjust_near x hi hs⟩ i hi
  simp [adjust,hne] at he

theorem Pinned.unit (hp : Pinned n r x) : fine n x := by
  by_contra hf
  obtain ⟨y,hh,hl⟩ := improve x hf
  exact hl.ne (congr_bill (hp.2 y ⟨hp.1,hl.le.trans hp.1,hh⟩)).symm

theorem last_bill (x : Clock) (n : ℕ) (s : ℤ) :
    bill (n+1) (adjust x (n+1) s) = bill n x + (drift x n+s).natAbs := by
  have hh (i) (hi : i ≤ n) : adjust x (n+1) s i = x i := by
    simp [adjust,show i ≠ n+1 by omega]
  rw [bill_next,congr_bill hh,hh n le_rfl]
  simp [adjust,drift,sub_add_eq_add_sub]

theorem Pinned.end (hp : Pinned (n+1) r x) :
    bill (n+1) x = r ∧ drift x n = 0 := by
  have h₁ := hp.costly le_rfl (s := 1) (by decide) (by decide)
  have h₂ := hp.costly le_rfl (s := -1) (by decide) (by decide)
  have h₃ := hp.1
  rw [last_bill] at h₁ h₂
  rw [bill_next,← drift] at h₃ ⊢
  omega

theorem Pinned.start (hp : Pinned n r x) (hn : 0 < n) :
    drift x 0 = 0 := by
  by_contra he
  have hu := hp.unit 0 hn
  let y := adjust x 0 (drift x 0)
  have hl := hp.costly (Nat.zero_le _) hu he
  have h := hp.1
  have ht := tail (show 1 ≤ n from hn) (x := x) (y := y) (fun j hj _ => by
    simp [y,adjust,show j ≠ 0 by omega])
  have hs : bill 1 y = bill 1 x := by
    rw [bill_next,bill_next 0 x,bill_zero,bill_zero]
    simp [y,adjust,drift]
    omega
  change r < bill n y at hl
  omega

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
