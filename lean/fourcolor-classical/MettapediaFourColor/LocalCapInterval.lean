import MettapediaFourColor.LocalCapExterior

/-!
# Choosing a return from one noncrossing pairing

A pentagonal gap has one port. A hexagonal gap has a first and a last
port. Ignore pairs that merely join the two nearest ports across the
spoke between two hexagons. Take a shortest remaining pair. All pairs
strictly inside it are ignored pairs. This picks out a contiguous strip
of double gaps, or two neighbouring ports next to a single gap.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false

inductive Tag
  | single | first | last
  deriving DecidableEq

/-- Linear order obtained by cutting the circle immediately before
a single gap. Only the positions strictly below n are used. -/
structure Ports where
  n : ℕ
  tag : ℕ → Tag
  start : 0 < n
  one : tag 0 = .single
  tile : ∀ i, i + 1 < n → (tag i = .first ↔ tag (i + 1) = .last)
  endGap : ∀ i, i < n → tag i = .first → i + 1 < n

namespace Ports

variable (r : Ports)

def skip (i j : ℕ) :=
  j = i + 1 ∧ r.tag i = .last ∧ r.tag j = .first

variable {V : Type} (A : SimpleGraph V) (z : ℕ → V)

/-- The input involves connectivity in one specified graph. -/
structure Matching : Prop where
  covers : ∀ i, i < r.n → ∃ j, j < r.n ∧ j ≠ i ∧ A.Reachable (z i) (z j)
  unique : ∀ i j k, i < r.n → j < r.n → k < r.n → i ≠ j → i ≠ k →
    A.Reachable (z i) (z j) → A.Reachable (z i) (z k) → j = k
  planar : ∀ i j k l, i < j → j < k → k < l → l < r.n →
    A.Reachable (z i) (z k) → A.Reachable (z j) (z l) → False

variable {r A z} {i j k : ℕ}

theorem Matching.inside (m : r.Matching A z)
    (link : A.Reachable (z i) (z j)) (ik : i < k) (kj : k < j) (top : j < r.n) :
    ∃ l, i < l ∧ l < j ∧ k ≠ l ∧ A.Reachable (z k) (z l) := by
  obtain ⟨l,hl,d,t⟩ := m.covers k (by omega)
  refine ⟨l,?_,?_,d.symm,t⟩
  · rcases lt_trichotomy l i with a|rfl|a
    · exact (m.planar l i k j a ik kj top t.symm link).elim
    · exact (kj.ne (m.unique _ _ _ hl (by omega) top (by omega) (by omega) t.symm link)).elim
    exact a
  rcases lt_trichotomy l j with a|rfl|a
  · exact a
  · exact (ik.ne (m.unique _ _ _ top (by omega) (by omega) (by omega) (by omega)
      link.symm t.symm)).elim
  exact (m.planar i k j l ik kj a hl link t).elim

structure Shortest (r : Ports) (A : SimpleGraph V) (z : ℕ → V) (i j : ℕ) : Prop where
  lt : i < j
  top : j < r.n
  link : A.Reachable (z i) (z j)
  useful : ¬r.skip i j
  inner : ∀ a b, i < a → a < b → b < j → A.Reachable (z a) (z b) → r.skip a b

theorem Matching.shortest (m : r.Matching A z) : ∃ i j, r.Shortest A z i j := by
  classical
  let ok (w : ℕ) := ∃ i j, i < j ∧ j < r.n ∧ A.Reachable (z i) (z j) ∧
    ¬r.skip i j ∧ j-i = w
  have some : ∃ w, ok w := by
    obtain ⟨j,b,t,h⟩ := m.covers 0 r.start
    refine ⟨j,0,j,by omega,b,h,?_,by omega⟩
    intro q
    exact Tag.noConfusion (r.one.symm.trans q.2.1)
  obtain ⟨i,j,h,b,e,u,w⟩ := Nat.find_spec some
  refine ⟨i,j,h,b,e,u,?_⟩
  intro l t a c d f
  by_contra v
  have low := Nat.find_min' some (show ok (t-l) from ⟨l,t,c,by omega,f,v,rfl⟩)
  omega

/-- Either the selected interval has length one, or it starts with
a double gap. -/
theorem Shortest.start (s : r.Shortest A z i j) (m : r.Matching A z) (long : i + 1 < j) :
    r.tag i = .first := by
  obtain ⟨l,h,b,d,e⟩ := m.inside s.link (Nat.lt_succ_self _) long s.top
  exact (r.tile i (long.trans s.top)).mpr (s.inner _ _ (by omega) (by omega) b e).2.1

theorem Shortest.next (s : r.Shortest A z i j) (m : r.Matching A z)
    (low : i ≤ k) (t : r.tag k = .first) (high : k + 1 < j) :
    k + 2 < j ∧ r.tag (k + 2) = .first ∧ A.Reachable (z (k + 1)) (z (k + 2)) := by
  obtain ⟨l,h,b,d,e⟩ := m.inside s.link (k := k + 1) (by omega) high s.top
  have last := (r.tile k (high.trans s.top)).mp t
  rcases lt_or_gt_of_ne d with a|a
  · obtain ⟨eq,_,f⟩ := s.inner _ _ (by omega) a b e
    subst l
    exact ⟨b,f,e⟩
  have q := (s.inner _ _ h a high e.symm).2.2
  cases last.symm.trans q

end Ports
end
end FourColor.Augment.Local.Cap
