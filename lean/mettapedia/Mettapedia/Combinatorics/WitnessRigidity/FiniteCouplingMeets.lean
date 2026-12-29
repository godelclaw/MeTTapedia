import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingWidth

/-!
# A meet construction that passes every principal threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset
open scoped Classical BigOperators

noncomputable section


universe u

variable {Y : Type u} [SemilatticeInf Y] [OrderBot Y] {b : Finset Y}

/-- One genuine request at each diagonal position. -/
def diagonal (b : Finset Y) (x : ↥b × ↥b) : Y := if x.1 = x.2 then x.1.val else ⊥

/-- Only one diagonal position carries the common upper bound. Distinct
positions can share a lower threshold via their meet. -/
def pool (z : ↥b) (y : Y) (x : ↥b × ↥b) : Y :=
  if x.1 = x.2 then (if x.1 = z then y else ⊥) else x.1.val ⊓ x.2.val

theorem passes (z : ↥b) {y : Y} (hy : ∀ a ∈ b, a ≤ y) :
    Thresholds (diagonal b) (pool z y) := by
  intro t
  by_cases hb : t = ⊥
  · simp [above,hb]
  have hd {x : ↥b × ↥b} (hx : x ∈ above (diagonal b) t) :
      x.1 = x.2 ∧ t ≤ x.1.val := by
    have hh := (mem_filter.mp hx).2
    unfold diagonal at hh
    split at hh
    · exact ⟨by assumption,hh⟩
    exact (hb (le_bot_iff.mp hh)).elim
  have he {x w : ↥b × ↥b} (hx : x ∈ above (diagonal b) t)
      (hw : w ∈ above (diagonal b) t) (h : x.1 = w.1) : x = w :=
    Prod.ext h ((hd hx).1.symm.trans (h.trans (hd hw).1))
  by_cases h : ∃ a c : ↥b, a ≠ c ∧ t ≤ a.val ∧ t ≤ c.val
  · obtain ⟨a,c,hne,ha,hc⟩ := h
    let r (i : ↥b) := if i = a then c else a
    apply card_le_card_of_injOn (fun x => (x.1,r x.1))
    · intro x hx
      have hr : x.1 ≠ r x.1 := by unfold r; split <;> grind
      have ht : t ≤ (r x.1).val := by unfold r;split <;> assumption
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp only [pool,hr,ite_false]
      exact le_inf (hd hx).2 ht
    exact fun _ hx _ hw hh => he hx hw (Prod.mk.inj hh |>.1)
  apply card_le_card_of_injOn (fun _ => (z,z))
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [pool] using (hd hx).2.trans (hy _ x.1.property)
  intro x hx w hw _
  exact he hx hw (by_contra fun hn => h ⟨x.1,w.1,hn,(hd hx).2,(hd hw).2⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
