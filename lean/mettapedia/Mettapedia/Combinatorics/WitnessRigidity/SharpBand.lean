import Mettapedia.Combinatorics.WitnessRigidity.BandProducts

/-!
# Sharp tradeoff between outside leaves and Hamming weight spread

All three inequalities are necessary and sufficient. The second
only affects the cases of zero and one block literal.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

variable {D : Diagram} {c n w k : ℕ}

theorem Formula.extreme (t : Formula D) (p : Bool) : ∃ v, D.bits p v = 0 := by
  induction t with
  | inner s => exact ⟨(),rfl⟩
  | outer s => exact ⟨!p,by cases p <;> rfl⟩
  | node _ _ _ ih ik =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨u,hu⟩ := ik
    exact ⟨(v,u),by simp [DeMorgan.node,hv,hu]⟩

theorem Diagram.Covers.interior (h : D.Covers k 0) (t : Formula D) :
    0 < k ∧ k < D.n := by
  obtain ⟨v,hv,kv⟩ := h (.inl true)
  obtain ⟨u,hu,ku⟩ := h (.inl false)
  have := t.cost_sum v
  have := t.cost_sum u
  have ne : v ≠ u := fun e => by simp [e,hu] at hv
  constructor
  · by_contra! e
    exact ne (t.zero_unique true (by omega) (by omega))
  by_contra! e
  exact ne (t.zero_unique false (by omega) (by omega))

theorem Diagram.Covers.loses_two (h : D.Covers k 0) (t : Formula D) :
    2^D.c + 3 ≤ 2^D.n := by
  classical
  have q : 2^D.c + 1 ≤ (D.band k 0).card := by
    rw [← (covers_iff t k 0).mp h,t.count_eq]
    exact card_image_le
  obtain ⟨v,hv⟩ := t.extreme true
  obtain ⟨u,hu⟩ := t.extreme false
  have e := t.cost_sum u
  have l := h.interior t
  have nv : v ∉ D.band k 0 := by simp [band,hv]; omega
  have nu : u ∉ D.band k 0 := by simp [band]; omega
  have ne : v ≠ u := by intro i; rw [i] at hv; omega
  have s := card_le_univ (insert v (insert u (D.band k 0)))
  rw [card_insert_of_notMem (by simp [ne,nv]),card_insert_of_notMem nu,env_card t] at s
  omega

theorem Attains.bounds (h : Attains c n w) :
    c+1 ≤ n ∧ c+2 ≤ n+w ∧ 5*c ≤ 3*n+2*w := by
  obtain ⟨D,t,rfl,rfl,k,h⟩ := attains_iff.mp h
  have i := h.information t
  have j := h.lower t
  refine ⟨i,?_,j⟩
  by_contra! bad
  have e : w = 0 := by omega
  subst w
  have hi := h.loses_two t
  rcases show (D.c = 0 ∧ D.n = 1) ∨ (D.c = 1 ∧ D.n = 2) by omega with ⟨e,f⟩|⟨e,f⟩ <;>
    rw [e,f] at hi <;> contradiction

theorem Attains.zero : Attains 0 2 0 := by
  refine attains_iff.mpr ⟨_, .node false (.outer false) (.outer true),rfl,rfl,1,?_⟩
  intro r
  change Code (Branch Empty Empty) at r
  rcases r with b|i|j|⟨i,_⟩
  · exact ⟨(b,!b),by cases b <;> exact ⟨rfl,le_rfl,le_rfl⟩⟩
  · exact i.elim
  · exact j.elim
  exact i.elim

theorem Attains.zeroWide : Attains 0 1 1 := by
  refine attains_iff.mpr ⟨_, .outer false,rfl,rfl,0,?_⟩
  intro r
  change Code Empty at r
  rcases r with b|i
  · exact ⟨b,by cases b <;> exact ⟨rfl,Nat.zero_le _,by decide⟩⟩
  exact i.elim

theorem attain_layer (h : c+2 ≤ n) (e : 5*c ≤ 3*n) : Attains c n 0 := by
  induction c using Nat.strong_induction_on generalizing n with
  | h c ih =>
    match c with
    | 0 => exact Attains.zero.pad h
    | 1 => exact Attains.one.pad h
    | 2 => exact Attains.two.pad h
    | 3 => exact Attains.three.pad h
    | 4 => exact Attains.four.pad (by omega)
    | m+5 =>
      have k := ih (m+2) (by omega) (n := n-5) (by omega) (by omega)
      have := k.add Attains.three
      exact this.pad (by omega)

theorem attain_band (h : c+1 ≤ n) (e : c+2 ≤ n+w) (d : 5*c ≤ 3*n+2*w) :
    Attains c n w := by
  induction w generalizing c n with
  | zero => exact attain_layer (by omega) (by omega)
  | succ w ih =>
    match c with
    | 0 => exact (Attains.zeroWide.pad h).widen (by omega)
    | 1 => exact (Attains.oneWide.pad h).widen (by omega)
    | 2 => exact (Attains.twoWide.pad h).widen (by omega)
    | m+3 =>
      have k := ih (c := m+2) (n := n-1) (by omega) (by omega) (by omega)
      exact k.extend.pad (by omega)

/-- Exact feasibility over all choices of signs and all binary gate trees. -/
theorem sharp_band : Attains c n w ↔ c+1 ≤ n ∧ c+2 ≤ n+w ∧ 5*c ≤ 3*n+2*w :=
  ⟨Attains.bounds,fun ⟨i,j,k⟩ => attain_band i j k⟩

theorem sharp_layer (d : 2 ≤ c) : Attains c n 0 ↔ 5*c ≤ 3*n := by
  rw [sharp_band]
  omega

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
