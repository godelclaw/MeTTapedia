import Mettapedia.Combinatorics.WitnessRigidity.QuantileTwo

/-!
# Induction along covers through a prescribed chain
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
open Finset Quantile
open scoped Classical

variable {X : Type*} [PartialOrder X] {R : X → Prop} {t : Finset X}

noncomputable section

/-- No legal point is strictly between the endpoints. -/
def Adjacent (R : X → Prop) (a b : X) :=
  a < b ∧ R a ∧ R b ∧ ∀ c, R c → a ≤ c → c ≤ b → c = a ∨ c = b

def Aligned (t : Finset X) (x : X) := ∀ z ∈ t, x ≤ z ∨ z ≤ x

structure Trace (R : X → Prop) (t : Finset X) : Prop where
  legal : ∀ x ∈ t, R x
  chain : ∀ x ∈ t, Aligned t x

theorem Trace.gap (h : Trace R t) {a b : X} (ha : Aligned t a) (hb : Aligned t b)
    (none : ∀ c, R c → Aligned t c → a < c → c < b → False) :
    ∀ x ∈ t, x ≤ a ∨ b ≤ x := by
  intro x hx
  by_cases hxa : x ≤ a
  · exact .inl hxa
  by_cases hbx : b ≤ x
  · exact .inr hbx
  exact (none x (h.legal x hx) (h.chain x hx)
    (lt_of_le_not_ge ((ha x hx).resolve_right hxa) hxa)
    (lt_of_le_not_ge ((hb x hx).resolve_left hbx) hbx)).elim

/-- Prove an interval property on each step of any refinement of the given
trace, then compose. Neither the order nor the trace is chosen by the price. -/
theorem Trace.induction [Fintype X] (h : Trace R t) (P : X → X → Prop)
    (self : ∀ a, P a a) (join : ∀ a b c, P a b → P b c → P a c)
    (step : ∀ a b, Adjacent R a b → (∀ z ∈ t, z ≤ a ∨ b ≤ z) → P a b)
    {a b : X} (hra : R a) (hrb : R b) (ha : Aligned t a) (hb : Aligned t b)
    (hab : a ≤ b) : P a b := by
  let size (x y : X) := (univ.filter (fun z => x ≤ z ∧ z ≤ y)).card
  have grow {x y z : X} (hxy : x < y) (hyz : y < z) :
      size x y < size x z ∧ size y z < size x z := by
    constructor
    · apply card_lt_card
      refine ⟨fun u hu => ?_,fun hn => ?_⟩
      · obtain ⟨hm,hx,hy⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨hm,hx,hy.trans hyz.le⟩
      · exact hyz.not_ge (mem_filter.mp
          (hn (mem_filter.mpr ⟨mem_univ z,(hxy.trans hyz).le,le_rfl⟩))).2.2
    · apply card_lt_card
      refine ⟨fun u hu => ?_,fun hn => ?_⟩
      · obtain ⟨hm,hy,hz⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨hm,hxy.le.trans hy,hz⟩
      · exact hxy.not_ge (mem_filter.mp
          (hn (mem_filter.mpr ⟨mem_univ x,le_rfl,(hxy.trans hyz).le⟩))).2.1
  generalize he : size a b = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    rw [← he] at ih
    rcases hab.eq_or_lt with rfl|hlt
    · exact self _
    by_cases hn : ∃ c, R c ∧ Aligned t c ∧ a < c ∧ c < b
    · obtain ⟨c,hrc,hc,hac,hcb⟩ := hn
      obtain ⟨l,r⟩ := grow hac hcb
      exact join a c b (ih _ l hra hrc ha hc hac.le rfl)
        (ih _ r hrc hrb hc hb hcb.le rfl)
    have hg := h.gap ha hb (fun c hr hc l r => hn ⟨c,hr,hc,l,r⟩)
    apply step a b ⟨hlt,hra,hrb,?_⟩ hg
    intro c hrc hac hcb
    rcases hac.eq_or_lt with he|hl
    · exact .inl he.symm
    rcases hcb.eq_or_lt with he|hr
    · exact .inr he
    have hc : Aligned t c := fun z hz => (hg z hz).elim
      (fun h => .inr (h.trans hac)) (fun h => .inl (hcb.trans h))
    exact (hn ⟨c,hrc,hc,hl,hr⟩).elim

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
