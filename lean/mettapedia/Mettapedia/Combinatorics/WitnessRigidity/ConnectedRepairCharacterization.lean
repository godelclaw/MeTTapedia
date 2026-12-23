import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairCeiling

/-!
# Exact characterization of states with no nonconstant unit move
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


theorem Pinned.sign (hp : Pinned n r x) (hi : i+1 < n)
    (ha : drift x i ≠ 0) (hb : drift x (i+1) ≠ 0) :
    drift x i = drift x (i+1) := by
  by_contra he
  have h₁ := hp.unit _ hi
  have h₀ := hp.unit i (by omega)
  let s := drift x (i+1)
  let y := adjust x (i+1) s
  have hy : r < bill n y := hp.costly hi.le h₁ hb
  have hh (j) (hj : j ≠ i+1) : x j = y j := by simp [y,adjust,hj]
  have hc (j) (hj : j ≤ i) := hh j (by omega)
  have ht := tail hi (x := x) (y := y) (fun j hj _ => hh j (by omega))
  have hl := hp.1
  have hw : y (i+1) = x (i+1) + drift x (i+1) := by simp [y,adjust,s]
  rw [bill_next,bill_next i x,bill_next (i+1) y,bill_next i y,← congr_bill hc,
    ← hc i le_rfl,← hh (i+1+1) (by omega)] at ht
  unfold drift at hw h₁ h₀ he ha hb
  omega

theorem isolated (hn : 2 ≤ n) : Pinned n r x ↔ bill n x = r ∧ Quiet n x := by
  constructor
  · intro hp
    obtain _|n := n
    · omega
    exact ⟨hp.end.1,hp.start (by omega),hp.end.2,hp.unit,fun _ => hp.sign⟩
  rintro ⟨he,hq⟩
  exact ⟨he.le,fun _ h => quiet hn hq h.2.2 (h.2.1.trans_eq he.symm)⟩

theorem Pinned.fixed (hp : Pinned n r x) (h : Path n r x y) : ∀ i ≤ n, x i = y i := by
  induction h with
  | single h => exact hp.2 _ h
  | @tail y z _ h ih =>
    obtain ⟨hy,hz,i,hi,hu,ha⟩ := h
    exact hp.2 z ⟨hp.1,hz,i,hi,by rwa [ih i hi],
      fun j hj hji => (ih j hj).trans (ha j hj hji)⟩

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
