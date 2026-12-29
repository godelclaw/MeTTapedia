import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingMeets

/-!
# Exact supplier capacities for every possible demand law
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset
open scoped Classical BigOperators

noncomputable section


universe u

variable {Y : Type u} [SemilatticeInf Y] [OrderBot Y] {b : Finset Y}

theorem pool_forced (z : ↥b) (y : Y) (hb : IsAntichain (· ≤ ·) (↑b : Set Y))
    (a : ↥b) (x : ↥b × ↥b) (h : a.val ≤ pool z y x) : x = (z,z) := by
  have he (c : ↥b) (hc : a.val ≤ c.val) : a = c :=
    Subtype.ext (by_contra fun hn => hb a.property c.property hn hc)
  unfold pool at h
  split at h
  · rename_i hxx
    split at h
    · rename_i hz
      exact Prod.ext hz (hxx.symm.trans hz)
    have hx := (he x.1 (h.trans bot_le)).symm.trans (he z (h.trans bot_le))
    exact Prod.ext hx (hxx.symm.trans hx)
  rename_i hne
  exact (hne ((he x.1 (h.trans inf_le_left)).symm.trans (he x.2 (h.trans inf_le_right)))).elim

theorem pool_width (z : ↥b) (y : Y) (hb : IsAntichain (· ≤ ·) (↑b : Set Y))
    {c : Y → ℕ} (h : Routes (diagonal b) (pool z y) (c ∘ pool z y)) : b.card ≤ c y := by
  let f (a : ↥b) := (a,a)
  have hi : Function.Injective f := fun _ _ he => (Prod.mk.inj he).1
  let u := univ.image f
  have hs : access (diagonal b) (pool z y) u ⊆ {(z,z)} := by
    intro w hw
    obtain ⟨x,hx,hxw⟩ := mem_access.mp hw
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact mem_singleton.mpr (pool_forced z y hb a w (by simpa [f,diagonal] using hxw))
  have hl := (routes_iff _ _ _).mp h u
  have ht := hl.trans (sum_le_sum_of_subset hs)
  simpa [u,card_image_of_injective _ hi,pool] using ht

/-- Supplies may have different costs even at incomparable values. The
quantifier over uniform sample sizes is essential to the reverse direction. -/
theorem width_exact {A : Y → Prop} (hA : A ⊥) (c : Y → ℕ) :
    (∀ y, WidthBelow A y (c y)) ↔
      ∀ (X : Type u) [Fintype X] (d s : X → Y),
        (∀ x, A (d x)) → Thresholds d s → Routes d s (c ∘ s) := by
  constructor
  · intro h X _ d s hd ht
    exact route_width hd (fun x => ht (d x)) (fun z => h (s z))
  intro h y b ha hy hb
  rcases b.eq_empty_or_nonempty with h0|⟨a,ha₀⟩
  · simp [h0]
  let z : ↥b := ⟨a,ha₀⟩
  apply pool_width z y hb
  apply h _ (diagonal b) (pool z y) _ (passes z hy)
  intro x
  unfold diagonal
  split
  · exact ha _ x.1.property
  exact hA

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
