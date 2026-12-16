import Mettapedia.Combinatorics.WitnessRigidity.IntervalColors

/-!
# Exact size of nonnegative and disjoint representations of Tribes

A group succeeds when its m bits equal a prescribed word.
The event of interest is that at least one group succeeds.
The proof permits arbitrary parenthesization and signs.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {m n s : ℕ} {u : ℤ → K} {i j : ℤ}
variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop} {a : Bool}
variable {p : Probe D} {q : Probe E} {t : Probe D}

/-- The gate label of a diagram describes its ambient formula.
The event itself takes a union at every internal group boundary. -/
inductive Tribes (m : ℕ) : (D : Diagram) → (D.Out → Prop) → ℕ → Prop
  | one {D : Diagram} (t : Formula D) (e : D.n = m) (x : D.Out) :
      Tribes m D (fun w => w = x) 1
  | union {D E : Diagram} {P : D.Out → Prop} {R : E.Out → Prop} {i j : ℕ}
      (a : Bool) (x : Tribes m D P i) (y : Tribes m E R j) :
      Tribes m (node a D E) (fun w => P w.1 ∨ R w.2) (i+j)

theorem Tribes.congr (h : D.Tribes m P s) (e : ∀ w, P w ↔ Q w) :
    D.Tribes m Q s := by rwa [← funext fun w => propext (e w)]

theorem Tribes.width (h : D.Tribes m P s) : D.n = s*m ∧ 0 < s := by
  induction h with
  | one _ e _ => simp [e]
  | union _ _ _ l r => exact ⟨by simp [node,l.1,r.1,add_mul],Nat.add_pos_left l.2 _⟩

theorem Tribes.probe (h : D.Tribes m P s) (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    ∃ p : Probe D, p.Bundle K m s P ∧ p.Colorable K m s P := by
  induction h with
  | @one D t e x =>
    obtain ⟨p,h⟩ := point_group K t x
    rw [e] at h
    exact ⟨p,h.base,_,_,h.colors⟩
  | union a _ _ l r =>
    obtain ⟨p,h,g⟩ := l
    obtain ⟨q,y,z⟩ := r
    exact ⟨_,h.append y a,g.prod z a⟩

def tribeCost (m s : ℕ) : ℕ :=
  if s%2 = 0 then (m+1)*fib m s else fib m s + 2*m*fib m (s-1)

theorem tribeCost_odd (m s : ℕ) : tribeCost m (2*s+1) = oddCost m s := by
  rw [tribeCost,ite_eq_right (by omega),Nat.add_sub_cancel]
  rfl

theorem tribeCost_even (m s : ℕ) : tribeCost m (2*s+2) = evenCost m s := by
  rw [tribeCost,ite_eq_left (by omega)]
  rfl

/-- An optimal nonnegative expansion can always be chosen disjoint. -/
theorem Tribes.optimum (h : D.Tribes m P s) (r : 2 ≤ m)
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    D.Optimum K P (tribeCost m s) := by
  have v := h.width.2
  obtain ⟨p,b,c⟩ := h.probe K
  rcases Nat.mod_two_eq_zero_or_one s with g|g
  · obtain ⟨t,rfl⟩ : ∃ t, s = 2*t+2 := ⟨s/2-1,by omega⟩
    rw [tribeCost_even]
    exact b.even r c.even
  obtain ⟨t,rfl⟩ : ∃ t, s = 2*t+1 := ⟨s/2,by omega⟩
  rw [tribeCost_odd]
  exact b.odd r c.odd

theorem Tribes.queries (h : D.Tribes m P s) (r : 2 ≤ m) {x y : K} (ne : x ≠ y) :
    D.PositiveQueries x y P n ↔ tribeCost m s ≤ n := by
  obtain ⟨_,b,_⟩ := h.probe K
  exact (h.optimum r K).queries b.tree ne

theorem Tribes.tiles_iff (h : D.Tribes m P s) (r : 2 ≤ m) :
    D.Tiles P n ↔ tribeCost m s ≤ n := (h.optimum r ℚ).partition

/-- A full restriction family whose zero fiber is a Tribes function. -/
theorem tribes_fiber (m s : ℕ) (r : 2 ≤ m) (v : 0 < s) :
    ∃ D, Formula D ∧ D.n = s*m ∧ D.c = s*(m-1) ∧ D.count univ = 2^D.c+1 ∧
      D.Tribes m (D.cell (.inl false)) s := by
  obtain ⟨D,x,t,b,d,e,h⟩ := singleton_zero (m-1)
  have f := (Tribes.one t (show D.n = m by omega) x).congr
    (Q := D.cell (.inl false)) (fun w => (h w).symm)
  suffices g : ∃ E, Formula E ∧ E.c = s*(m-1) ∧ E.Full ∧ E.Tribes m (E.cell (.inl false)) s by
    obtain ⟨E,z,l,i,k⟩ := g
    exact ⟨E,z,k.width.1,l,(full_iff z).mpr i,k⟩
  induction s, v using Nat.le_induction with
  | base => exact ⟨D,t,by simpa using d,b,f⟩
  | succ s _ ih =>
    obtain ⟨E,z,l,i,k⟩ := ih
    refine ⟨_,.node false z t,?_,i.join ⟨b.active,b.forced _⟩,
      (k.union false f).congr (fun w => ?_)⟩
    · change E.c+D.c = _
      rw [l,d,add_mul,one_mul]
    exact absorb_iff.symm

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
