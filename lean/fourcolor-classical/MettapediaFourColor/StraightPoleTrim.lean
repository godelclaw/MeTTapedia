import MettapediaFourColor.StraightPoleTripleEnd

/-!
# A disjoint choice of charges on short runs
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

namespace Incidence

variable {n : ℕ}

def trim (f : Index n → Prop) (i : Index n) := f i ∧ ¬f (i+2)

theorem skip_trim (f : Index n → Prop) : SkipTwo (trim f) :=
  fun _ m k => m.2 k.1

/-- Each overlap starting at i consumes two distinct shared sites.
Take the middle and then the first end if possible. -/
theorem trim_count (f p : Index n → Prop) [DecidablePred f] [DecidablePred p]
    (sub : ∀ i, p i → f i)
    (link : ∀ i, f i → f (i + 2) →
      f (i + 1) ∧ ¬p (i + 1) ∧ (p i → ¬p (i + 2)) ∧ ¬f (i + 2 + 1)) :
    (Finset.univ.filter f).card + (Finset.univ.filter p).card ≤
      2 * (Finset.univ.filter (trim f)).card := by
  let hit (i) := f i ∧ f (i+2)
  let m (i) : ℕ := if hit i then 1 else 0
  let l (i) : ℕ := if hit i ∧ ¬p i then 1 else 0
  let r (i) : ℕ := if hit i ∧ p i then 1 else 0
  let k (i) : ℕ := if trim f i then 1 else 0
  let c (i) : ℕ := if f i then 1 else 0
  let u (i) : ℕ := if p i then 1 else 0
  have split (i) : m i + k i = c i ∧ l i + r i = m i := by
    unfold m l r k c hit trim
    constructor <;> split_ifs <;> first | omega | tauto
  have support (i) : m (i+1) + l (i+2) + r i + u (i+2) ≤ c (i+2) := by
    have nd : i+1+1 = i+2 := by abel
    have eq : i+1+2 = i+2+1 := by abel
    have pay : u (i+2) ≤ c (i+2) := by
      have := sub (i+2)
      unfold u c
      split_ifs <;> first | omega | tauto
    by_cases v : hit i
    · obtain ⟨_,_,other,off⟩ := link i v.1 v.2
      have a : ¬hit (i+1) := fun h => off (eq ▸ h.2)
      have b : ¬hit (i+2) := fun h => off (link _ h.1 h.2).1
      unfold m l r u c
      simp only [a,b,v,v.2,false_and,true_and,ite_false,ite_true]
      split_ifs <;> first | omega | tauto
    by_cases a : hit (i+1)
    · obtain ⟨yes,no,_,off⟩ := link _ a.1 a.2
      rw [nd] at yes no
      have b : ¬hit (i+2) := fun h => off (by rw [eq,show i+2+1+1 = i+2+2 by abel]; exact h.2)
      simp [m,l,r,u,c,a,b,v,yes,no]
    by_cases b : hit (i+2) ∧ ¬p (i+2)
    · simp [m,l,r,u,c,a,v,b.1,b.1.1,b.2]
    unfold m l r
    simp [a,b,v,pay]
  have shift (g : Index n → ℕ) (d) : (∑ i, g (i+d)) = ∑ i, g i :=
    Equiv.sum_comp (Equiv.addRight d) g
  have cost := Finset.sum_le_sum (s := Finset.univ) fun i _ => support i
  simp only [Finset.sum_add_distrib,shift m,shift l,shift u,shift c] at cost
  have one := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => (split i).1
  have two := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => (split i).2
  rw [Finset.sum_add_distrib] at one two
  change (∑ i, m i) + (∑ i, k i) = (∑ i, c i) at one
  change (∑ i, l i) + (∑ i, r i) = (∑ i, m i) at two
  have cnt (g : Index n → Prop) [DecidablePred g] :
      (∑ i, if g i then 1 else 0 : ℕ) = (Finset.univ.filter g).card := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [← cnt f,← cnt p,← cnt (trim f)]
  change (∑ i, c i) + (∑ i, u i) ≤ 2 * ∑ i, k i
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
