import Mettapedia.Combinatorics.WitnessRigidity.BlockReadings
import Mettapedia.Combinatorics.WitnessRigidity.LayerCharacteristic
import Mettapedia.Combinatorics.WitnessRigidity.TightZeros

/-!
# Quadratic traces on the conference section

Identify a good point with zero, and each bad diagonal point
with its triple of missing symbols. Every valid degree-two
equation becomes linear in the six signals, while separating
zero from all triples takes degree three.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ConferenceSection

open Observation

abbrev Sample := Option (Fin 20)

def probe : Sample → Finset Site
  | none => accepted 0
  | some i => rejected i

def signal : Sample → Finset (Fin 6)
  | none => ∅
  | some i => univ.filter (fun j => (labels i.val).testBit j.val)

theorem signal_card (i : Fin 20) : (signal (some i)).card = 3 := by
  revert i
  decide +kernel

theorem signal_inj : Function.Injective (fun i => signal (some i)) := by
  have check : ∀ i j : Fin 20, (∀ k : Fin 6, (labels i.val).testBit k.val =
      (labels j.val).testBit k.val) → i = j := by decide +kernel
  intro i j h
  apply check i j
  intro k
  have e := congrArg (fun s => k ∈ s) h
  simpa [signal] using e

theorem signal_full : FullLayer signal 3 := by
  refine ⟨?_,⟨none,rfl⟩,?_⟩
  · rintro (_|i)
    · exact Or.inl rfl
    exact Or.inr (signal_card i)
  let A := univ.image (fun i => signal (some i))
  have sub : A ⊆ univ.powersetCard 3 := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _,signal_card i⟩
  have eq := eq_of_subset_of_card_le sub (by
    unfold A
    rw [card_powersetCard,card_univ,card_image_of_injective _ signal_inj,
      card_univ,Fintype.card_fin,Fintype.card_fin]
    decide)
  intro x hx
  obtain ⟨i,_,e⟩ := mem_image.mp (show x ∈ A by
    rw [eq]; exact mem_powersetCard.mpr ⟨subset_univ _,hx⟩)
  exact ⟨some i,e⟩

theorem signal_lower : Detects (bits F signal) (origin F signal) 3 := by
  exact (exact_iff.mp (signal_full.prime (K := F) 3 (by decide))).2

theorem signal_hit (i : Sample) : origin F signal i ≠ 0 ↔ table (probe i) ≠ 0 := by
  rw [origin_nonzero]
  cases i with
  | none => exact iff_of_true rfl (accepted_in 0)
  | some i =>
    have ne : signal (some i) ≠ ∅ := card_pos.mp (by rw [signal_card]; decide) |>.ne_empty
    simp [ne,probe,rejected_out]

def target (x : Finset Site) := table x ≠ 0

theorem probe_hull (i : Sample) : Hull (bits F id) target 1 (probe i) := by
  cases i with
  | none => exact hull_of_mem (accepted_in 0)
  | some i => exact fun g h z => affine_zeros (power_one.mp h) z i

def response (u : ℕ → F) (s : Sample) (n : ℕ) :=
  dot (fun j => if h : j < 6 then bit F (⟨j,h⟩ : Fin 6) (signal s) else 0) u n

theorem response_cheap (u : ℕ → F) (n : ℕ) (hn : n ≤ 6) :
    (fun s => response u s n) ∈ power (bits F signal) 1 := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    have h : n < 6 := hn
    simp only [response,dot,dite_eq_left h,mul_comm _ (u n)]
    exact Submodule.add_mem _ (ih (by omega)) (Submodule.smul_mem _ (u n)
      (read_bit F signal ⟨n,h⟩))

theorem response_value (u : ℕ → F) (i : Fin 20) :
    response u (some i) 5 = triple u i.val := by
  simp [response,dot,triple,signal,bit]

theorem response_zero (u : ℕ → F) : response u none 5 = 0 := by
  simp [response,dot,signal,bit]

theorem signal_cheap : traces (bits F id) target 2 probe ⊆ power (bits F signal) 1 := by
  rintro _ ⟨g,hg,hz,rfl⟩
  obtain ⟨u,h⟩ := quadratic_rule (power_id.mp hg)
  have he : (fun i => g (probe i)) = fun s => response u s 5 := by
    funext s
    cases s with
    | none => exact (hz _ (accepted_in 0)).trans (response_zero u).symm
    | some i =>
      have zero := predict_zero (g := fun n => g (point n)) recon (sample_zero hz) i.val
      exact (h i).trans (by rw [zero,zero_add,response_value])
  rw [he]
  exact response_cheap u _ (by decide)

end ConferenceSection

end Mettapedia.Combinatorics.WitnessRigidity
