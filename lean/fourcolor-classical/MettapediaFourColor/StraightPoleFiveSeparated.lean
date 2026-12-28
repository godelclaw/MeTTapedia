import MettapediaFourColor.StraightPoleDiscount

/-!
# Five independent centres from a global balance
-/
namespace FourColor.Augment.Local.Straight.Surround.Selection
open SimpleGraph
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {s I : Finset W} {w : W → ℕ} {a b c x y z : W}

theorem price_discount (u d p : ℕ) (full : u ≤ 116) (le : p ≤ d) (two : p ≤ 2)
    (shared : 2 ≤ d → u ≤ 100) (corner : d = 2 → p = 2 → u ≤ 87)
    (triple : d = 3 → u ≤ 64) (four : d = 4 → u ≤ 36) (small : d ≤ 4) :
    2*u + p * (2*u) + (d-p)*100 ≤ 522 := by
  interval_cases d <;> interval_cases p <;> omega

variable {N : W → ℕ} (price : Credit G s w N) (thin : ThinLinks G s)
include price thin

theorem charge_discount (opt : Best G s w I) (hx : x ∈ I) :
    loadAt G s I w x ≤ 522 := by
  have mx := opt.subset hx
  have le := (Finset.card_le_card (exclusive_subset G s I x)).trans (price.degree x mx)
  apply (opt.discount_sum price hx).trans
  refine price_discount _ _ _ (price.full x mx) le (opt.two hx thin)
    (price.shared x mx) ?_ (price.triple x mx) (price.four x mx) (price.small x mx)
  intro num two
  obtain ⟨y,z,hy,hz,ne⟩ := Finset.one_lt_card_iff.mp
    (show 1 < (exclusive G s I x).card by omega)
  exact price.corner x mx num ⟨y,exclusive_subset G s I x hy,
    z,exclusive_subset G s I x hz,opt.pair hx hy hz ne⟩

theorem five (many : 1056 ≤ ∑ y ∈ s, w y) :
    ∃ t ⊆ s, Separate G t ∧ 5 ≤ t.card := by
  obtain ⟨t,opt⟩ := select G s w
  have sum := Finset.sum_le_sum (s := t) fun x hx => charge_discount price thin opt hx
  rw [Finset.sum_const,smul_eq_mul] at sum
  have := opt.total
  exact ⟨t,opt.subset,opt.free,by omega⟩

end
end FourColor.Augment.Local.Straight.Surround.Selection
