import Mettapedia.Combinatorics.WitnessRigidity.CubeWidth

/-!
# The exact width of ternary indicators in the stability interval

The underlying truth values live in the ternary field. The cut
factorizations and bias queries may use any field. For all such
fields and all pairs of distinct biases the width is the same.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {D : CopyMap ι J} {M H B : Finset J} {o : ι → ℕ} {a : F}
  {j : J} {i : ι} {r n : ℕ}

variable {K : Type*} [Field K] {f : Finset ι → F} {m d : ℕ}

def physicalCost (D : CopyMap ι J) (M H : Finset J) :=
  if H = ∅ then cubeCost D M else threshold (repeated D H).card

omit [DecidableEq ι] in
theorem physicalCost_le (D : CopyMap ι J) (M H : Finset J) :
    physicalCost D M H ≤ 6 := by
  unfold physicalCost cubeCost threshold
  split_ifs <;> decide

theorem Indicator.physical_width (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (hd : DegreeLE f d) (lo : 2^m ≤ weight f) (hi : 2 * weight f < 3*2^m) :
    ∃ (D : CopyMap ι (Source ι)) (M H : Finset (Source ι)) (a : F),
      H ⊆ M ∧ (H = ∅ ∨ 4 ≤ H.card) ∧ Encodes f D M (slice M H a) ∧
        ∀ r : ℕ, LinearWidth (truth K (models f)) r ↔ physicalCost D M H ≤ r := by
  rcases lo.eq_or_lt with he|hl
  · obtain ⟨D,M,_,hc⟩ := hf.minimum_cube hn hd he.symm
    refine ⟨D,M,∅,0,empty_subset _,.inl rfl,by rwa [slice_empty],fun r => ?_⟩
    rw [hc.models_eq,physicalCost,ite_eq_left rfl]
    exact cube_width_iff (fun _ hj => hc.odd.cover hj)
  · obtain ⟨D,M,H,a,_,hs,hk,hc⟩ := (hf.thin_iff hn).mp ⟨hd,hl,hi⟩
    have hh : 4 ≤ H.card := by omega
    refine ⟨D,M,H,a,hs,.inr hh,hc,fun r => ?_⟩
    have ne : H ≠ ∅ := card_pos.mp (by omega) |>.ne_empty
    rw [hc.models_eq,physicalCost,ite_eq_right ne]
    exact CopyMap.Covers.width_iff (fun _ hj => hc.odd.cover hj) hs hh

theorem Indicator.six (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (hd : DegreeLE f d) (lo : 2^m ≤ weight f) (hi : 2 * weight f < 3*2^m) :
    LinearWidth (truth K (models f)) 6 := by
  obtain ⟨D,M,H,_,_,_,_,he⟩ := hf.physical_width (K := K) hn hd lo hi
  exact (he _).mpr (physicalCost_le D M H)

theorem Indicator.six_bias (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (hd : DegreeLE f d) (lo : 2^m ≤ weight f) (hi : 2 * weight f < 3*2^m)
    {p q : ι → K} (hne : ∀ i, p i ≠ q i) :
    LinearWidth (fun x => partition (models f) (bernoulli (Channel.chooseBias p q x))) 6 :=
  (LinearWidth.iff_bias hne).mpr (hf.six hn hd lo hi)

end Mettapedia.Combinatorics.WitnessRigidity
