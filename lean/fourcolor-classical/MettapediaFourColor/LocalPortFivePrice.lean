import MettapediaFourColor.LocalPortFiveCeiling

/-!
# Pricing the unfilled pentagons at any set of their neighbours

Choose any integral weights on vertices. If each selected pentagon sees
weight at least r then each remaining hole costs at least r. All prices
apply to the same restored field, even when the neighbourhoods overlap.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s : Finset W} {h : W} {p q : W → Ink}

variable [G.LocallyFinite] [Finite W]

def capacity (G : SimpleGraph W) [G.LocallyFinite] (h : W) := (G.degree h - 3) / 2

theorem Best.price (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ x ∈ s, G.degree x = 5) (sep : ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y)
    (a : Finset W) (w : W → ℕ) {r : ℕ}
    (seen : ∀ x ∈ t, r ≤ ∑ h ∈ a, if G.Adj h x then w h else 0) :
    r * t.card ≤ ∑ h ∈ a, capacity G h * w h := by
  classical
  have bound (h : W) (_ : h ∈ a) :
      (∑ x ∈ t, if G.Adj h x then w h else 0) ≤ capacity G h * w h := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    change holesAt G t h ≤ capacity G h
    have := b.limit d five sep h
    unfold capacity
    omega
  calc
    _ = ∑ _x ∈ t, r := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ t, ∑ h ∈ a, if G.Adj h x then w h else 0 := Finset.sum_le_sum seen
    _ ≤ _ := by rw [Finset.sum_comm]; exact Finset.sum_le_sum bound

theorem Best.cover (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ x ∈ s, G.degree x = 5) (sep : ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y)
    (a : Finset W) (cover : ∀ x ∈ t, ∃ h ∈ a, G.Adj h x) :
    t.card ≤ ∑ h ∈ a, capacity G h := by
  have seen (x : W) (hx : x ∈ t) : 1 ≤ ∑ h ∈ a, if G.Adj h x then 1 else 0 := by
    obtain ⟨h,hh,e⟩ := cover x hx
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact Finset.card_pos.mpr ⟨h,Finset.mem_filter.mpr ⟨hh,e⟩⟩
  simpa only [one_mul,mul_one] using b.price d five sep a (fun _ => 1) seen

theorem restore_near (d : Triple.Atlas R)
    (five : ∀ x ∈ s, G.degree x = 5) (sep : ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y)
    (a : Finset W) (low : ∀ h ∈ a, G.degree h ≤ 6)
    (cover : ∀ x ∈ s, ∃ h ∈ a, G.Adj h x) (ok : Vertex.Proper (erase G (· ∈ s)) p) :
    ∃ t q, Best G s p t q ∧ t.card ≤ a.card ∧ s.card ≤ (s \ t).card + a.card := by
  classical
  obtain ⟨t,q,b⟩ := best ok
  have bound (x : W) (hx : x ∈ a) : capacity G x ≤ 1 := by
    have := low x hx
    unfold capacity
    omega
  have num := (b.cover d five sep a (fun x hx => cover x (b.sub hx))).trans
    (Finset.sum_le_sum bound)
  rw [Finset.sum_const,smul_eq_mul,mul_one] at num
  exact ⟨t,q,b,num,by rw [Finset.card_sdiff_of_subset b.sub]; omega⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
