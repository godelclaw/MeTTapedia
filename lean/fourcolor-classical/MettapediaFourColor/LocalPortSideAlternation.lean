import MettapediaFourColor.LocalPortChamberOdd

/-!
# Alternating links

An edge bit which distinguishes adjacent edges rules out odd
closed walks. A backtrack can be erased wherever it occurs,
including across the closing point.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} {H : SimpleGraph U} {x y z w : U} {b : U → F2}

structure Alternating (H : SimpleGraph U) (t : U → U → F2) : Prop where
  swap : ∀ ⦃x y⦄, H.Adj x y → t x y = t y x
  turn : ∀ ⦃x y z⦄, H.Adj x y → H.Adj y z → t x y = t y z → x = z

variable {t : U → U → F2}

theorem straighten (alt : Alternating H t)
    (e : H.Adj x y) (p : H.Walk y z) (f : H.Adj z w) :
    (∃ q : H.Walk x w, q.length = p.length) ∨
    (t x y = t z w ↔ p.length % 2 = 1) := by
  induction p generalizing x with
  | @nil i =>
    by_cases h : t x i = t i w
    · obtain rfl := alt.turn e f h
      exact .inl ⟨.nil,rfl⟩
    exact .inr (by simp [h])
  | @cons i j k d p ih =>
    by_cases h : t x i = t i j
    · obtain rfl := alt.turn e d h
      exact .inl ⟨p.concat f,by simp⟩
    rcases ih d f with ⟨q,eq⟩|r
    · exact .inl ⟨.cons e q,by simp [eq]⟩
    right
    rw [Walk.length_cons,show (p.length + 1) % 2 = 1 ↔ ¬p.length % 2 = 1 by omega,← r]
    exact (show ∀ a b c : F2, a ≠ b → (a = c ↔ b ≠ c) by decide +kernel) _ _ _ h

theorem shorter (alt : Alternating H t)
    (p : H.Walk x x) (odd : p.length % 2 = 1) :
    ∃ y, ∃ q : H.Walk y y, q.length % 2 = 1 ∧ q.length < p.length := by
  cases p with
  | nil => simp at odd
  | @cons _ y _ e p =>
    cases p with
    | nil => exact (e.ne rfl).elim
    | @cons _ j _ d p =>
      obtain ⟨z,r,f,eq⟩ := p.exists_cons_eq_concat d
      rw [eq, Walk.length_cons, Walk.length_concat] at odd ⊢
      rcases straighten alt e r f with ⟨q,h⟩|h
      · exact ⟨_,q,by omega,by omega⟩
      have same := (h.mpr (by omega)).symm
      have eq' := alt.turn f e same
      exact ⟨_,r.copy rfl eq',by simpa using (show r.length % 2 = 1 by omega),by simp⟩

theorem even (alt : Alternating H t) (p : H.Walk x x) : p.length % 2 = 0 := by
  by_contra no
  let P (n : ℕ) := ∃ y, ∃ q : H.Walk y y, q.length % 2 = 1 ∧ q.length = n
  have found : ∃ n, P n := ⟨_,x,p,by omega,rfl⟩
  obtain ⟨_,q,h,r⟩ := Nat.find_spec found
  obtain ⟨_,s,odd,lt⟩ := shorter alt q h
  exact Nat.find_min found (lt.trans_eq r) ⟨_,s,odd,rfl⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
