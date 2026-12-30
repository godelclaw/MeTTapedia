import Mettapedia.Combinatorics.WitnessRigidity.IsolationSignatures
import Mettapedia.Combinatorics.WitnessRigidity.BoundedPairs

/-!
# The cost of covering points fewer than three times
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead Isolation LabelCover
open scoped Classical

noncomputable section

variable {K Y : Type*} [Fintype K] {F : K → Finset Y}
variable {U W : Finset K} {S T : Finset Y} {a D t n : ℕ} {i j k z : K} {x y : Y}


variable [Fintype Y]

def singles (F : K → Finset Y) := univ.filter fun y => (incident F y).card = 1

theorem single_bound (hf : IsolatesSmall F a) (ha : 2 ≤ a) :
    (singles F).card ≤ Fintype.card K := by
  have hh : (singles F).image (incident F) ⊆ univ.image (fun i : K => ({i} : Finset K)) := by
    intro S h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj⟩ := card_eq_one.mp (mem_filter.mp hy).2
    exact mem_image.mpr ⟨j,mem_univ _,hj.symm⟩
  rw [← card_image_of_injective (singles F) (hf.separates ha)]
  exact (card_le_card hh).trans (card_image_le.trans_eq card_univ)

omit [Fintype Y] in
theorem covered (hf : IsolatesSmall F a) (ha : 0 < a) (y : Y) :
    0 < (incident F y).card := by
  obtain ⟨j,hj⟩ := hf {y} (singleton_nonempty _) ((card_singleton _).le.trans ha)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (({y} : Finset Y) ∩ F j).card)
  obtain ⟨hy,hx'⟩ := mem_inter.mp hx
  obtain rfl := mem_singleton.mp hy
  exact card_pos.mpr ⟨j,mem_incident.mpr hx'⟩

theorem incidence (hf : IsolatesSmall F a) (ha : 2 ≤ a) :
    3 * Fintype.card Y ≤ (∑ j, (F j).card) + 2 * Fintype.card K +
      (pairPoints F univ).card := by
  have hh (y : Y) (_ : y ∈ univ) :
      3 ≤ (incident F y).card + 2*tick (y ∈ singles F) + tick (y ∈ pairPoints F univ) := by
    have := covered hf (by omega) y
    by_cases h : (incident F y).card = 1
    · rw [tick_true (by simpa [singles] using h : y ∈ singles F)]
      omega
    by_cases e : (incident F y).card = 2
    · rw [tick_true (by simpa [pairPoints] using e : y ∈ pairPoints F univ)]
      omega
    omega
  have hs := sum_le_sum hh
  have he : ∑ y, (incident F y).card = ∑ j, (F j).card := signature_sum F univ
  simp only [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← mul_sum,tick_sum,he] at hs
  rw [show univ.filter (fun y => y ∈ singles F) = singles F by ext;simp,
    show univ.filter (fun y => y ∈ pairPoints F univ) = pairPoints F univ by ext;simp] at hs
  have := single_bound hf ha
  omega

theorem triple (hf : IsolatesSmall F a) (ha : 2*t ≤ a) (ht : 0 < t)
    (hk : Fintype.card K < (D+1)^t) {m : ℕ} (hm : ∀ i, (F i).card ≤ m) :
    3 * Fintype.card Y ≤ Fintype.card K * (m + D + t + 2) := by
  have hp := few_pairs hf ha ht hk univ
  rw [card_univ,mul_comm (D+t)] at hp
  have he := sum_le_sum (fun i (_ : i ∈ univ) => hm i)
  rw [sum_const,card_univ,smul_eq_mul] at he
  have hh := incidence hf (by omega)
  calc
    _ ≤ _ := hh
    _ ≤ Fintype.card K * m + 2 * Fintype.card K + Fintype.card K * (D+t) :=
      Nat.add_le_add (Nat.add_le_add_right he _) hp
    _ = _ := by ring

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
