import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceCharge

/-!
# Two distinct lower bounds for the same task
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
variable {k d : ℕ}
def Hits (x : Data J B) (l : Finset (J × B)) := ∃ w ∈ l, ok x w

/-- Only promised inputs are charged. Repeated reads are free here. -/
def Affordable (J B : Type*) [DecidableEq J] [DecidableEq B] (k d : ℕ) :=
  ∃ q : Strategy (Site J B) (Finset (J × B)),
    ∀ x, yes x = true → Hits x (answer q x) ∧ (answer q x).card ≤ k ∧
      (run x q).1.toFinset.card ≤ d

def Bounds (m r k d : ℕ) :=
  0 < k ∧ (m + r ≤ k + 1 ∨ (0 < d ∧ r + 1 ≤ d + k ∧ m * r + 1 ≤ d + k * r))

theorem necessary (hm : 2 ≤ Fintype.card J) (hr : 2 ≤ Fintype.card B)
    (h : Affordable J B k d) : Bounds (Fintype.card J) (Fintype.card B) k d := by
  obtain ⟨q,hq⟩ := h
  let x : Data J B := fun _ => true
  have hx : yes x = true := (yes_iff _).mpr (.inl rfl)
  let s := (run x q).1.toFinset
  have hc : covers s (answer q x) := by
    intro y hy hb
    have hh := agree q x y (fun i hi => (hy i (List.mem_toFinset.mpr hi)).symm)
    change Hits y (run x q).2
    rw [hh]
    exact (hq y hb).1
  obtain ⟨hk,ha⟩ := cover_bound hc hm hr
  obtain ⟨_,hk',hd⟩ := hq x hx
  refine ⟨hk.trans_le hk',?_⟩
  rcases ha with ha|⟨hs,ha⟩
  · left; omega
  right
  refine ⟨hs.trans_le hd,ha.trans (Nat.add_le_add hd hk'),?_⟩
  let p := q.bind (fun a => .stop a.toList)
  have he : Returns ok yes p := by
    intro y hy
    simpa [answer,p,run_bind,run] using (show ∃ w ∈ answer q y, ok y w from (hq y hy).1)
  let _ : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y,hy,hu⟩ := list_lower full_yes sound (check_width hr) p he
  have hh : Fintype.card J * Fintype.card B + 1 ≤
      (run y q).1.toFinset.card + (answer q y).card * Fintype.card B := by
    simpa [p,answer,run_bind,run,Site,add_comm] using hu
  exact hh.trans (Nat.add_le_add (hq y hy).2.2 (Nat.mul_le_mul_right _ (hq y hy).2.1))

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
