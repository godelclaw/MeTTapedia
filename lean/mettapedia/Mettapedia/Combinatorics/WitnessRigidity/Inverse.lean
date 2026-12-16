import Mettapedia.Combinatorics.WitnessRigidity.Parity

/-!
# An inverse theorem for small ternary indicators

For a degree bound d and n coordinates write M = 2^(n-d). Over the
ternary field, every Boolean indicator of weight strictly between M
and 3M/2 is built from a single affine check on odd copy blocks.
The endpoint M has just pins and odd copy blocks. The degree bound
is exact in both cases.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {i j : ι}
variable {C : Layout ι} {d : ℕ}

def Indicator (f : Finset ι → F) : Prop := ∀ x, f x = 0 ∨ f x = 1

omit [Fintype ι] [DecidableEq ι] in
theorem Indicator.alternating (h : Indicator f) : Alternating (twist f) := by
  intro u hu
  rcases h u with h₀|h₁
  · simp [twist,h₀] at hu
  · simp [twist,h₁]

/-- At fixed degree bound, use n = d + m to avoid truncated subtraction. -/
theorem DegreeLE.pivot {m : ℕ} (h : DegreeLE f d) (hn : Fintype.card ι = d + m)
    (hw : 0 < weight f) (small : weight f < 2 * 2^m) :
    ∃ Y, Pivot (twist f) Y ∧ Y.card = m := by
  obtain ⟨Y,p⟩ := exists_pivot (weight_pos.mp (show 0 < weight (twist f) by
    rwa [weight_twist]))
  have hi := p.le (degree_iff.mp h)
  have he := p.minimum
  rw [weight_twist] at he
  refine ⟨Y,p,?_⟩
  by_contra ht
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ Y.card by omega)
  rw [pow_succ] at hp
  omega

/-- The order certified by the degree bound cannot increase under
the small-weight hypothesis. -/
theorem DegreeLE.tight {m : ℕ} (h : DegreeLE f d) (hn : Fintype.card ι = d + m)
    (hw : 0 < weight f) (small : weight f < 2 * 2^m) :
    ∀ e < d, ¬ DegreeLE f e := by
  obtain ⟨Y,p,hy⟩ := h.pivot hn hw small
  intro e he hd
  have := p.le (degree_iff.mp hd)
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem twist_ne (f : Finset ι → F) (x : Finset ι) :
    twist f x ≠ 0 ↔ f x ≠ 0 := by simp [twist]

theorem cell_twist (f : Finset ι → F) (Y y : Finset ι) :
    cell (twist f) Y y = cell f Y y := by ext; simp [twist_ne]

theorem Presents.untwist (h : Presents (twist f) Y C g) : Presents f Y C g :=
  ⟨h.valid,h.linear,fun y hy => (cell_twist _ _ _).symm.trans (h.cells y hy)⟩

/-- Structure theorem at minimum support. -/
theorem Indicator.minimum {m : ℕ} (hf : Indicator f) (hd : DegreeLE f d)
    (hn : Fintype.card ι = d + m) (hw : weight f = 2^m) :
    ∃ Y C, Y.card = m ∧ Presents f Y C (fun _ => 0) ∧ C.OddInputs Y ∧
      ∀ j, ∃ r, (C j).src = .inl r := by
  have h₀ : 0 < 2^m := Nat.two_pow_pos _
  obtain ⟨Y,p,hy⟩ := hd.pivot hn (by omega) (by omega)
  obtain ⟨C,hC,hs⟩ := p.present_min (by rw [weight_twist,hw,hy])
  exact ⟨Y,C,hy,hC.untwist,hC.odd_min p hf.alternating,hs⟩

/-- Layout form of the inverse theorem below three halves. It includes
arbitrary numbers of pins, complemented copies and unused inputs. -/
theorem Indicator.inverse {m : ℕ} (hf : Indicator f) (hd : DegreeLE f d)
    (hn : Fintype.card ι = d + m) (lo : 2^m < weight f) (hi : 2 * weight f < 3 * 2^m) :
    ∃ Y C g, Y.card = m ∧ Presents f Y C g ∧ C.OddBlocks Y ∧
      weight f = 2^m + misses Y g := by
  obtain ⟨Y,p,hy⟩ := hd.pivot hn (by omega) (by omega)
  have t : Thin (twist f) Y := by rwa [Thin, weight_twist,hy]
  obtain ⟨C,g,hC,hc,hw⟩ := p.present_thin t (by rwa [weight_twist,hy])
  rw [weight_twist,hy] at hw
  have hO := hC.odd p hf.alternating hc (by omega) (by rw [hy]; omega)
  exact ⟨Y,C,g,hy,hC.untwist,hO,hw⟩

end Mettapedia.Combinatorics.WitnessRigidity
