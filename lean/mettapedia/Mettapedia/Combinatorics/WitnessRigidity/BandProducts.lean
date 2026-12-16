import Mettapedia.Combinatorics.WitnessRigidity.BandExamples

/-!
# Composing Hamming band witnesses

AND combines full restriction families. A new component only needs
to supply its live codes and the neutral constant. This saves one
outside input when adding a block literal and allowing one more
weight.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {a b p : Bool}

variable {k w j z : ℕ}

theorem Covers.product (h : D.Covers k w)
    (g : ∀ r, r ≠ Sum.inl false → ∃ v, E.cut v = r ∧ j ≤ E.bits true v ∧ E.bits true v ≤ j+z) :
    (node false D E).Covers (k+j) (w+z) := by
  intro r
  have lift (x y) (hy : y ≠ .inl false) (e : step false x y = r) :
      ∃ v, (node false D E).cut v = r ∧
        k+j ≤ (node false D E).bits true v ∧ (node false D E).bits true v ≤ k+j+(w+z) := by
    obtain ⟨v,hv,lv,uv⟩ := h x
    obtain ⟨t,ht,lt,ut⟩ := g y hy
    refine ⟨(v,t),?_,?_⟩
    · change step false (D.cut v) (E.cut t) = r
      exact (congrArg₂ (step false) hv ht).trans e
    change k+j ≤ D.bits true v + E.bits true t ∧ D.bits true v + E.bits true t ≤ k+j+(w+z)
    omega
  rcases r with b|i|j|⟨i,j⟩
  · exact lift (.inl b) (.inl true) (by simp) (by cases b <;> rfl)
  · exact lift (.inr i) (.inl true) (by simp) rfl
  · exact lift (.inl true) (.inr j) (by simp) rfl
  · exact lift (.inr i) (.inr j) (by simp) rfl

theorem Covers.add (h : D.Covers k w) (g : E.Covers j z) : (node false D E).Covers (k+j) (w+z) :=
  h.product fun r _ => g r

theorem Covers.widen (h : D.Covers k w) (e : w ≤ z) : D.Covers k z := by
  intro r
  obtain ⟨v,hv,x,y⟩ := h r
  exact ⟨v,hv,x,by omega⟩

theorem Covers.pad (h : D.Covers k w) :
    (node false D (outer true)).Covers (k+0) (w+0) := by
  apply h.product
  intro r ne
  change Code Empty at r
  rcases r with b|i
  case inr => exact i.elim
  cases b
  · exact (ne rfl).elim
  exact ⟨false,rfl,le_rfl,le_rfl⟩

theorem Covers.extend (h : D.Covers k w) :
    (node false D (node true (outer false) (inner false))).Covers (k+0) (w+1) := by
  apply h.product
  intro r ne
  change Code (Branch Empty Unit) at r
  rcases r with b|i|j|⟨i,_⟩
  · cases b
    · exact (ne rfl).elim
    exact ⟨(true,()),rfl,Nat.zero_le _,le_rfl⟩
  · exact i.elim
  · exact ⟨(false,()),rfl,le_rfl,Nat.zero_le _⟩
  exact i.elim

end Diagram

/-- Some read-once formula on exactly c block literals and n other
literals attains all restrictions in some band of width w. -/
def Attains (c n w : ℕ) : Prop :=
  ∃ D : Diagram, Formula D ∧ D.c = c ∧ D.n = n ∧
    ∃ k, D.count (D.band k w) = 2^c + 1

variable {c n w d m z : ℕ}

theorem attains_iff : Attains c n w ↔
    ∃ D : Diagram, Formula D ∧ D.c = c ∧ D.n = n ∧ ∃ k, D.Covers k w := by
  constructor
  · rintro ⟨D,t,rfl,rfl,k,h⟩
    exact ⟨D,t,rfl,rfl,k,(Diagram.covers_iff t k w).mpr h⟩
  rintro ⟨D,t,rfl,rfl,k,h⟩
  exact ⟨D,t,rfl,rfl,k,(Diagram.covers_iff t k w).mp h⟩

namespace Attains

theorem add (h : Attains c n w) (g : Attains d m z) : Attains (c+d) (n+m) (w+z) := by
  obtain ⟨D,t,rfl,rfl,k,h⟩ := attains_iff.mp h
  obtain ⟨E,u,rfl,rfl,j,g⟩ := attains_iff.mp g
  exact attains_iff.mpr ⟨_, .node false t u,rfl,rfl,_,h.add g⟩

theorem pad (h : Attains c n w) (e : n ≤ m) : Attains c m w := by
  induction e with
  | refl => exact h
  | step _ ih =>
    obtain ⟨D,t,rfl,rfl,k,g⟩ := attains_iff.mp ih
    exact attains_iff.mpr ⟨_, .node false t (.outer true),rfl,rfl,_,g.pad⟩

theorem widen (h : Attains c n w) (e : w ≤ z) : Attains c n z := by
  obtain ⟨D,t,rfl,rfl,k,h⟩ := attains_iff.mp h
  exact attains_iff.mpr ⟨_,t,rfl,rfl,k,h.widen e⟩

theorem extend (h : Attains c n w) : Attains (c+1) (n+1) (w+1) := by
  obtain ⟨D,t,rfl,rfl,k,h⟩ := attains_iff.mp h
  exact attains_iff.mpr ⟨_,.node false t (.node true (.outer false) (.inner false)),
    rfl,rfl,_,h.extend⟩

theorem one : Attains 1 3 0 :=
  attains_iff.mpr ⟨_,Examples.one_formula,rfl,rfl,1,Examples.one_covers⟩

theorem oneWide : Attains 1 2 1 :=
  attains_iff.mpr ⟨_,Examples.oneWide_formula,rfl,rfl,0,Examples.oneWide_covers⟩

theorem twoWide : Attains 2 3 1 :=
  attains_iff.mpr ⟨_,Examples.twoWide_formula,rfl,rfl,1,Examples.twoWide_covers⟩

theorem two : Attains 2 4 0 :=
  attains_iff.mpr ⟨_,Examples.two_formula,rfl,rfl,2,Examples.two_covers⟩

theorem three : Attains 3 5 0 :=
  attains_iff.mpr ⟨_,Examples.three_formula,rfl,rfl,2,Examples.three_covers⟩

theorem four : Attains 4 7 0 :=
  attains_iff.mpr ⟨_,Examples.four_formula,rfl,rfl,2,Examples.four_covers⟩

end Attains

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
