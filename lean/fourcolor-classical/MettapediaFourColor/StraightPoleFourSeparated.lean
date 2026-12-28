import MettapediaFourColor.StraightPoleLoad

/-!
# Four independent centres from a total weight of six hundred
-/
namespace FourColor.Augment.Local.Straight.Surround.Selection
open SimpleGraph
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {s I : Finset W} {w : W → ℕ} {a b c x y z : W}

variable {N : W → ℕ} (price : Prices G s w N) (thin : ThinLinks G s)
include price thin

theorem charge (opt : Best G s w I) (hx : x ∈ I) :
    loadAt G s I w x + extra (w x) ≤ 375 := by
  have mx := opt.subset hx
  have le := (Finset.card_le_card (exclusive_subset G s I x)).trans (price.degree x mx)
  apply (Nat.add_le_add_right (opt.load price hx) _).trans
  refine price_test _ _ _ (price.full x mx) le (opt.two hx thin) ?_
    (price.triple x mx) (price.four x mx) (price.small x mx)
  intro num two
  obtain ⟨y,z,hy,hz,ne⟩ := Finset.one_lt_card_iff.mp
    (show 1 < (exclusive G s I x).card by omega)
  exact price.corner x mx num ⟨y,exclusive_subset G s I x hy,
    z,exclusive_subset G s I x hz,opt.pair hx hy hz ne⟩

theorem packed (opt : Best G s w I) :
    2 * (∑ y ∈ s, w y) + ∑ x ∈ I, extra (w x) ≤ 375 * I.card := by
  have sum := Finset.sum_le_sum (s := I) fun x hx => charge price thin opt hx
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_comm] at sum
  exact (Nat.add_le_add_right opt.total _).trans sum

theorem four (many : 600 ≤ ∑ y ∈ s, w y) :
    ∃ t ⊆ s, Separate G t ∧ 4 ≤ t.card := by
  obtain ⟨t,opt⟩ := select G s w
  have := packed price thin opt
  exact ⟨t,opt.subset,opt.free,by omega⟩

end
end FourColor.Augment.Local.Straight.Surround.Selection
