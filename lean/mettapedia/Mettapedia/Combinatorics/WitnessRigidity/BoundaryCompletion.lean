import Mettapedia.Combinatorics.WitnessRigidity.BoundaryChart

/-!
# Completing the signed values on a pivot cube
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


open LayerClosure

theorem chart_left (p : Pivot f Y) (z : Finset Y) :
    chart f Y z ∩ Y = embed Y z := by
  ext i
  have sub := embed_subset Y z
  by_cases e : i ∈ Y
  · have l : predict f Y i (embed Y z) = bit F i (embed Y z) := by
      apply p.predict_of_constant sub
      intro x hx
      rw [← (mem_cell.mp hx).2]
      simp [bit,e]
    simp [chart,e,l,bit]
  simp [e,notMem_mono sub e]

theorem chart_inj (p : Pivot f Y) : Function.Injective (chart f Y) := by
  intro z t e
  have v := chart_left p z
  rw [e,chart_left p] at v
  exact map_injective _ v.symm

def phase (a : F) {I : Type*} (z : Finset I) := a * (-1:F)^z.card

theorem phase_ne {I : Type*} {a : F} (nz : a ≠ 0) (z : Finset I) : phase a z ≠ 0 :=
  mul_ne_zero nz (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem chart_phase (p : Pivot f Y) {z : Finset Y} (one : (cell f Y (embed Y z)).card = 1) :
    f (chart f Y z) = phase (face f Y ∅) z := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  have c : chart f Y z = x := by
    ext i
    have d := p.predict_single i (embed_subset Y z) one (show x ∈ _ by simp [hx])
    simp [chart,← d,bit]
  have e := p.lower.constant le_rfl (embed_subset Y z)
  rw [signed,face_eq_sum _ _ (embed Y z),hx,sum_singleton,embed_card] at e
  rw [c,phase,← e,mul_comm _ (f x),mul_assoc,← mul_pow]
  simp

theorem chart_right (p : Pivot f Y) (hx : f x ≠ 0)
    (one : (cell f Y (x ∩ Y)).card = 1) :
    chart f Y (restrictTo Y x) = x := by
  ext i
  have d := p.predict_single i inter_subset_right one (mem_cell.mpr ⟨hx,rfl⟩)
  simp [chart,embed_restrict,← d,bit]

theorem phase_order {I : Type*} [Fintype I] [DecidableEq I] (a : F) :
    Vanishes (phase a : Finset I → F) (Fintype.card I) := by
  unfold phase
  simpa using (parity_on F (univ : Finset I)).scale a

def completion (f : Finset ι → F) (Y : Finset ι) :=
  transfer (chart f Y) (phase (face f Y ∅))

theorem complete_order (p : Pivot f Y) (big : 4 < 2^Y.card)
    (one : ∀ y ⊆ Y, y ≠ ∅ → (cell f Y y).card = 1) :
    Vanishes (completion f Y) Y.card := by
  simpa [completion] using (phase_order _).transfer (chart_read p big one)

theorem complete_hit (p : Pivot f Y) (z : Finset Y) :
    completion f Y (chart f Y z) = phase (face f Y ∅) z :=
  transfer_hit (chart_inj p).injOn (phase_ne p.detects z)

theorem complete_size (p : Pivot f Y) : weight (completion f Y) = 2^Y.card := by
  rw [completion,weight_transfer (chart_inj p).injOn,weight,filter_true_of_mem]
  · simp
  exact fun z _ => phase_ne p.detects z

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
