import Mettapedia.Combinatorics.WitnessRigidity.FiberCornerBalance

/-!
# Preserving all required answers outside the repairable columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
open Finset CrossRead SkipLaw SkipTrace PercentRead FiberMonitor FiberReserve
open scoped Classical

noncomputable section


variable {I B V : Type} [AddCancelCommMonoid V]
variable {v : I → V} {s : V} {x y z p q : Bits I} {S T U : Finset I} {i j : I}
variable {d : B → Block I} {a c : B} {G : I → I → Prop}

/-- Keep the anchor bit only when both anchor blocks queried it and
both proposed replacement blocks omit it. -/
def fill (d : B → Block I) (a c : B) (x p q y : Bits I) (i : I) :=
  if single d a c x i ∨ i ∈ (d a).reads p ∨ i ∈ (d c).reads q then y i else x i

def Read (d : B → Block I) (x : Bits I) (i : I) := ∃ k, i ∈ (d k).reads x

theorem misses (hp : Varies d a x p) (hr : Read d p i) (ha : i ∉ (d a).reads p) :
    p i = x i ∧ ∃ k, k ≠ a ∧ i ∈ (d k).reads x := by
  obtain ⟨k,hk⟩ := hr
  have hn : k ≠ a := by rintro rfl; contradiction
  rw [(d k).fixed _ _ (hp k hn)] at hk
  exact ⟨hp k hn i hk,k,hn,hk⟩

theorem observed (hx : Read d x i) (hp : Read d p i) (hq : Read d q i)
    (hu : Varies d a x p) (hv : Varies d c x q)
    (ha : Agrees p y ((d a).reads p)) (hc : Agrees q y ((d c).reads q))
    (hr : ∀ k, k ≠ a → k ≠ c → Agrees x y ((d k).reads x)) (hn : a ≠ c) :
    BalancedAt x p q (fill d a c x p q y) i := by
  have he : p i = x i ∨ q i = x i := by
    obtain ⟨k,hk⟩ := hx
    by_cases h : k = a
    · exact .inr (hv k (h ▸ hn) i hk)
    exact .inl (hu k h i hk)
  by_cases h : i ∈ (d a).reads p
  · have hy : p i = fill d a c x p q y i :=
      (ha i h).symm.trans (ite_eq_left (Or.inr (Or.inl h))).symm
    right
    refine ⟨?_,hy⟩
    by_cases ht : i ∈ (d c).reads q
    · exact he.elim (fun h' => (hc i ht).symm.trans ((ha i h).trans h')) id
    exact (misses hv hq ht).1
  obtain ⟨he',k,hk,hi⟩ := misses hu hp h
  left
  refine ⟨he',?_⟩
  unfold fill
  by_cases ht : i ∈ (d c).reads q
  · exact (hc i ht).symm.trans (ite_eq_left (Or.inr (Or.inr ht))).symm
  obtain ⟨he'',l,hl,hj⟩ := misses hv hq ht
  rw [he'']
  split
  · next h' =>
    by_cases h₁ : k = c
    · by_cases h₂ : l = a
      · subst k l
        exact False.elim (h'.elim (fun h₀ => h₀.elim (· hj) (· hi)) (fun e => e.elim h ht))
      exact (hr l h₂ hl i hj).symm
    exact (hr k hk h₁ i hi).symm
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
