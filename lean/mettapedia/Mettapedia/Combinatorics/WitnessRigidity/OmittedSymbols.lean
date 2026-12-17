import Mettapedia.Combinatorics.WitnessRigidity.AverageCost
import Mettapedia.Combinatorics.WitnessRigidity.ConferencePowers

/-!
# Six overlapping moment certificates on the conference probes

Omit one symbol from the triples. The sum over the ten remaining
triples recovers the origin in degree two. Each triple appears in
exactly three such certificates.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ConferenceSection

open Observation

variable {g : Sample → F}

def prize : Sample → ℕ
  | none => 12
  | some _ => 1

def center : Sample → F
  | none => 1
  | some _ => 0

def test (c : Fin 6) : Sample → F
  | none => -1
  | some i => if c ∈ signal (some i) then 0 else 1

theorem test_cost (s : Sample) :
    ∑ c, (test c s).val ≤ 3 * prize s := by
  cases s with
  | none => decide +kernel
  | some i =>
    have eq (c) : (test c (some i)).val =
        if c ∉ signal (some i) then 1 else 0 := by
      by_cases h : c ∈ signal (some i) <;> simp [test,h,ZMod.val_one_eq_one_mod]
    simp_rw [eq,sum_boole]
    have e : univ.filter (fun c => c ∉ signal (some i)) = univ \ signal (some i) := by
      ext; simp
    rw [e,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,signal_card]
    exact le_rfl

theorem test_pair (c : Fin 6) :
    Observation.pair (test c) g =
      -g none + ∑ i : Fin 20, if c ∈ signal (some i) then 0 else g (some i) := by
  simp [Observation.pair,Fintype.sum_option,test,ite_mul]

theorem test_center (c : Fin 6) : Observation.pair (test c) center = -1 := by
  simp [test_pair,center]

def chosen (c : Fin 6) := univ.filter (fun i : Fin 20 => c ∉ signal (some i))

theorem chosen_image (c : Fin 6) :
    (chosen c).image (fun i => signal (some i)) = (univ.erase c).powersetCard 3 := by
  ext s
  rw [mem_image,mem_powersetCard]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨fun x hx => mem_erase.mpr ⟨by
      rintro rfl
      exact (mem_filter.mp h).2 hx,mem_univ _⟩,signal_card i⟩
  rintro ⟨hs,hc⟩
  obtain ⟨_|i,rfl⟩ := signal_full.onto _ hc
  · simp [signal] at hc
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun h => notMem_erase _ _ (hs h)⟩,rfl⟩

theorem test_zero (c : Fin 6) (h : g ∈ power (bits F signal) 2) :
    Observation.pair (test c) g = 0 := by
  obtain ⟨u,hu,e⟩ := power_bits.mp h
  have z : InitialZeros F 3 3 := by
    intro r hr hr'
    interval_cases r <;> decide
  have b := z.recover (A := univ.erase c) (by simp) hu.degree (by decide)
  rw [← chosen_image,sum_image signal_inj.injOn] at b
  rw [test_pair]
  simp_rw [e]
  have eq : ∑ i ∈ chosen c, u (signal (some i)) =
      ∑ i : Fin 20, if c ∈ signal (some i) then 0 else u (signal (some i)) := by
    rw [chosen,sum_filter]
    simp only [ite_not]
  rw [← eq,b]
  exact neg_add_cancel _

theorem test_order (c : Fin 6) : Order (bits F signal) (test c) 3 :=
  fun _ hn u h => test_zero c (finite_product u h (by omega))

end ConferenceSection

end Mettapedia.Combinatorics.WitnessRigidity
