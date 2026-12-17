import Mettapedia.Combinatorics.WitnessRigidity.RankProjection

/-!
# Quadratic recovery strictly below seven quarters

The retained physical coordinates can contain any prescribed pivot.
There are at most two additional coordinates, with no bound on
the ambient arity.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → F}
  {Y S : Finset ι} {m d : ℕ}

theorem Pivot.seven_quarters (p : Pivot f Y) (t : 4 * weight f < 7 * 2^Y.card) :
    ∃ S, Y ⊆ S ∧ S.card ≤ Y.card+2 ∧ AffineProjection f S := by
  obtain ⟨S,hs,hc,e⟩ := Filtration.project p
  have := Filtration.rank_bound p t
  exact ⟨S,hs,by omega,e⟩

theorem Pivot.cell_below_seven_quarters (p : Pivot f Y)
    (t : 4 * weight f < 7 * 2^Y.card) (y : Finset ι) : (cell f Y y).card ≤ 4 := by
  obtain ⟨S,hs,hc,a⟩ := p.seven_quarters t
  exact (a.cell_bound hs y).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show S.card - Y.card ≤ 2 by omega))

theorem Vanishes.seven_quarters_iff (hw : 0 < weight f) (t : 4 * weight f < 7 * 2^m) :
    Vanishes f m ↔ ∃ S, m ≤ S.card ∧ S.card ≤ m+2 ∧ AffineProjection f S ∧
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
      omega
    obtain ⟨S,hs,hc,a⟩ := p.seven_quarters (by rwa [hy])
    exact ⟨S,hy ▸ card_le_card hs,by omega,a,(h.projected_cost _).degree⟩
  rintro ⟨S,hs,_,a,g⟩
  exact (a.degree_iff hs).mpr g

theorem DegreeLE.seven_quarters (h : DegreeLE f d)
    (hn : Fintype.card ι = d+m) (hw : 0 < weight f) (t : 4 * weight f < 7 * 2^m) :
    ∃ (E : ι → Finset ι → F) (g : Finset ι → F), (∀ i, LinearForm (E i)) ∧
      DegreeLE g 2 ∧ ∀ x, f x ≠ 0 ↔ (∀ i, E i x = 0) ∧ g x ≠ 0 := by
  have v : Vanishes (twist f) m := by
    simpa only [hn,Nat.add_sub_cancel_left] using degree_iff.mp h
  obtain ⟨S,_,hc,a,hg⟩ := (Vanishes.seven_quarters_iff
    (by rwa [weight_twist]) (by rwa [weight_twist])).mp v
  obtain ⟨E,he,e⟩ := a.equations
  exact ⟨E,_,he,(hg.cost.mono (show S.card-m ≤ 2 by omega)).degree,
    fun x => (twist_ne f x).symm.trans (e x)⟩

end Mettapedia.Combinatorics.WitnessRigidity
