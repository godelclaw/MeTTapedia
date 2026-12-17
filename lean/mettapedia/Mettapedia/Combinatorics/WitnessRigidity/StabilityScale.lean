import Mettapedia.Combinatorics.WitnessRigidity.AllRanks
import Mettapedia.Combinatorics.WitnessRigidity.SevenQuarters

/-!
# The entire scale of ternary affine recovery below twice minimum

At a fixed fractional deficit below twice the minimum, the number
of extra affine parameters and the degree after projection are
both bounded by one plus the binary logarithm of its reciprocal.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

open Filtration Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → F}
  {Y S : Finset ι} {m d r : ℕ}

/-- Relative weight strictly below 2 − 2^(−r). -/
def Below (w m r : ℕ) := 2^r * w + 2^m < 2^r * (2 * 2^m)

theorem Below.twice {w : ℕ} (h : Below w m r) : w < 2 * 2^m :=
  lt_of_not_ge fun n => h.not_ge ((Nat.mul_le_mul_left _ n).trans (Nat.le_add_right ..))

theorem Pivot.stability_rank (p : Pivot f Y) (t : Below (weight f) Y.card r) :
    finrank F (residualSpace f Y) ≤ r := by
  by_contra! h
  have v := rank_weight p
  let k := finrank F (residualSpace f Y) - (r+1)
  have e : finrank F (residualSpace f Y) = k+(r+1) := by unfold k; omega
  change 2^finrank F (residualSpace f Y) * _ ≤ 2^finrank F (residualSpace f Y) * _ + _ at v
  rw [e,pow_add,pow_succ _ r] at v
  have a := Nat.mul_lt_mul_of_pos_left t (show 0 < 2^k by positivity)
  have b := Nat.mul_le_mul_right (2^Y.card) (Nat.one_le_pow k 2 (by decide))
  linarith

theorem Pivot.stability (p : Pivot f Y) (t : Below (weight f) Y.card r) :
    ∃ S, Y ⊆ S ∧ S.card ≤ Y.card+r ∧ AffineProjection f S ∧
      DegreeLE (projected f S) r := by
  obtain ⟨S,sub,sz,o⟩ := project p
  have := p.stability_rank t
  exact ⟨S,sub,by omega,o,((p.lower.projected_cost S).mono (by omega)).degree⟩

theorem Pivot.cell_stability (p : Pivot f Y) (t : Below (weight f) Y.card r) (y : Finset ι) :
    (cell f Y y).card ≤ 2^r := by
  obtain ⟨S,sub,sz,o,_⟩ := p.stability t
  exact (o.cell_bound sub y).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show S.card - Y.card ≤ r by omega))

theorem Vanishes.stability_iff (hw : 0 < weight f) (t : Below (weight f) m r) :
    Vanishes f m ↔ ∃ S, m ≤ S.card ∧ S.card ≤ m+r ∧ AffineProjection f S ∧
      DegreeLE (projected f S) (S.card-m) := by
  constructor
  · intro h
    obtain ⟨Y,p⟩ := exists_pivot (weight_pos.mp hw)
    have hy : Y.card = m := by
      have := p.le h
      by_contra hn
      have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ Y.card by omega)
      rw [pow_succ] at he
      have := p.minimum
      have := t.twice
      omega
    obtain ⟨S,hs,hc,a,_⟩ := p.stability (by rwa [hy] : Below (weight f) Y.card r)
    exact ⟨S,hy ▸ card_le_card hs,by omega,a,(h.projected_cost _).degree⟩
  rintro ⟨S,hs,_,a,g⟩
  exact (a.degree_iff hs).mpr g

theorem DegreeLE.stability (h : DegreeLE f d)
    (hn : Fintype.card ι = d+m) (hw : 0 < weight f) (t : Below (weight f) m r) :
    ∃ (E : ι → Finset ι → F) (g : Finset ι → F), (∀ i, LinearForm (E i)) ∧
      DegreeLE g r ∧ ∀ x, f x ≠ 0 ↔ (∀ i, E i x = 0) ∧ g x ≠ 0 := by
  have v : Vanishes (twist f) m := by
    simpa only [hn,Nat.add_sub_cancel_left] using degree_iff.mp h
  obtain ⟨S,_,hc,a,hg⟩ := (Vanishes.stability_iff
    (by rwa [weight_twist]) (r := r) (by rwa [weight_twist])).mp v
  obtain ⟨E,he,e⟩ := a.equations
  exact ⟨E,_,he,(hg.cost.mono (show S.card-m ≤ r by omega)).degree,
    fun x => (twist_ne f x).symm.trans (e x)⟩

end Mettapedia.Combinatorics.WitnessRigidity
