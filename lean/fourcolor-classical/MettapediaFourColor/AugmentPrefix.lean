import MettapediaFourColor.AugmentRup

/-! # An obstruction to pure cut exchanges with an arbitrary exterior

The top hexagon, adapter and four rows of a six-wire tube expose
six vertices in the next row. Each record lists a centre, its old
partner first (unless it is the free vertex zero) and its two other
neighbours. No conditions at the exposed vertices are imposed beyond
the edges meeting the patch.
-/
namespace FourColor.Augment.Prefix
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section

def one (a b c : Bool) : Bool :=
  (a || b || c) && !(a && b) && !(a && c) && !(b && c)

def row (r h : ℕ → Bool) (x a b c : ℕ) (old : Bool) : Bool :=
  (if old then h x == h a && (h x || !(r x == r a)) else true) &&
    one (if old then h x else r x == r a) (r x == r b) (r x == r c)

def patch (p : ℕ → ℕ → ℕ → ℕ → Bool → Prop) : Prop :=
  p 0 1 5 6 false ∧ p 1 8 0 2 true ∧ p 2 10 1 3 true ∧
  p 3 12 2 4 true ∧ p 4 14 3 5 true ∧ p 5 16 0 4 true ∧
  p 6 7 0 17 true ∧ p 7 6 8 18 true ∧ p 8 1 7 9 true ∧
  p 9 19 8 10 true ∧ p 10 2 9 11 true ∧ p 11 22 10 12 true ∧
  p 12 3 11 13 true ∧ p 13 24 12 14 true ∧ p 14 4 13 15 true ∧
  p 15 26 14 16 true ∧ p 16 5 15 17 true ∧ p 17 28 6 16 true ∧
  p 18 29 7 19 true ∧ p 19 9 18 20 true ∧ p 20 21 19 34 true ∧
  p 21 20 22 36 true ∧ p 22 11 21 23 true ∧ p 23 38 22 24 true ∧
  p 24 13 23 25 true ∧ p 25 40 24 26 true ∧ p 26 15 25 27 true ∧
  p 27 30 26 28 true ∧ p 28 17 27 29 true ∧ p 29 18 28 31 true ∧
  p 30 27 31 41 true ∧ p 31 32 29 30 true ∧ p 32 31 33 46 true ∧
  p 33 34 32 48 true ∧ p 34 33 20 35 true ∧ p 35 50 34 36 true ∧
  p 36 37 21 35 true ∧ p 37 36 38 52 true ∧ p 38 23 37 39 true ∧
  p 39 42 38 40 true ∧ p 40 25 39 41 true ∧ p 41 43 30 40 true ∧
  p 42 39 43 53 true ∧ p 43 41 42 44 true ∧ p 44 58 43 45 true ∧
  p 45 46 44 60 true ∧ p 46 45 32 47 true ∧ p 47 48 46 62 true ∧
  p 48 47 33 49 true ∧ p 49 64 48 50 true ∧ p 50 35 49 51 true ∧
  p 51 52 50 54 true ∧ p 52 51 37 53 true ∧ p 53 55 42 52 true ∧
  p 54 65 51 55 true ∧ p 55 53 54 56 true ∧ p 56 70 55 57 true ∧
  p 57 72 56 58 true ∧ p 58 44 57 59 true ∧ p 59 60 58 74 true ∧
  p 60 59 45 61 true ∧ p 61 76 60 62 true ∧ p 62 63 47 61 true ∧
  p 63 62 64 66 true ∧ p 64 49 63 65 true ∧ p 65 54 64 67 true

set_option maxHeartbeats 1500000 in
-- Reconstruct the propagation steps on the 66 rows as ordinary proofs.
set_option maxRecDepth 8192 in
theorem impossible (r h : ℕ → Bool) :
    ¬ patch (fun x a b c k => row r h x a b c k = true) := by
  intro hyp
  simp only [patch, row, one, Bool.false_eq_true, ite_true, ite_false, Bool.true_and] at hyp
  refute_rows hyp

theorem map {p q : ℕ → ℕ → ℕ → ℕ → Bool → Prop}
    (h : ∀ x a b c k, p x a b c k → q x a b c k) : patch p → patch q := by
  unfold patch
  repeat' first | apply And.imp | exact h _ _ _ _ _

theorem collect {p q : ℕ → ℕ → ℕ → ℕ → Bool → Prop} :
    patch p → patch q → patch (fun x a b c k => p x a b c k ∧ q x a b c k) := by
  have step {a b c d u : Prop} (h : b → d → u) :
      a ∧ b → c ∧ d → (a ∧ c) ∧ u :=
    fun i j => ⟨⟨i.1,j.1⟩,h i.2 j.2⟩
  unfold patch
  repeat' first | apply step | exact And.intro

variable {V : Type} {G M N : SimpleGraph V} {q r : V → F2}

structure At (G M : SimpleGraph V) (x a b c : V) (k : Bool) : Prop where
  neighbours : ∀ y, G.Adj x y ↔ y = a ∨ y = b ∨ y = c
  ab : a ≠ b
  bc : b ≠ c
  ac : a ≠ c
  old : M.Adj x a ↔ k = true
  right : ¬ M.Adj x b
  third : ¬ M.Adj x c

open scoped Classical in
def retained (M N : SimpleGraph V) (x : V) : Bool := decide (∃ y, M.Adj x y ∧ N.Adj x y)

private theorem kept (s : State G M q) (N : SimpleGraph V) {x y : V} (e : M.Adj x y) :
    retained M N x = true ↔ N.Adj x y := by
  classical
  simp only [retained,decide_eq_true_eq]
  exact ⟨fun ⟨_,m,h⟩ => s.unique m e ▸ h,fun h => ⟨y,e,h⟩⟩

private theorem eq_of_new (t : State G N r) (e : F2 ≃ Bool) {x y : V}
    (a : G.Adj x y) (cut : N.Adj x y → r x = r y) :
    (e (r x) == e (r y)) = true ↔ N.Adj x y := by
  rw [beq_iff_eq,e.injective.eq_iff]
  exact ⟨fun h => Classical.byContradiction fun n => t.signs a n h,cut⟩

private theorem single (u v w : Bool) :
    one u v w = true ↔ (u = true ∨ v = true ∨ w = true) ∧
      (u = true → v = true → False) ∧ (u = true → w = true → False) ∧
      (v = true → w = true → False) := by
  cases u <;> cases v <;> cases w <;> decide

private theorem read (s : State G M q) (t : State G N r)
    (e : F2 ≃ Bool) {x a b c : V} {k : Bool} (atX : At G M x a b c k)
    (full : ¬Free N x)
    (cut : ∀ y, N.Adj x y → ¬M.Adj x y → r x = r y) :
    (if k then retained M N x == retained M N a && (retained M N x || e (r x) != e (r a))
     else true) = true ∧
    one (if k then retained M N x else e (r x) == e (r a))
      (e (r x) == e (r b)) (e (r x) == e (r c)) = true := by
  have ha := (atX.neighbours a).mpr (.inl rfl)
  have hb := (atX.neighbours b).mpr (.inr (.inl rfl))
  have hc := (atX.neighbours c).mpr (.inr (.inr rfl))
  constructor
  · cases k
    · rfl
    have old := atX.old.mpr rfl
    have eq : retained M N x = retained M N a := by
      rw [Bool.eq_iff_iff,kept s N old,kept s N old.symm,adj_comm]
    simp only [ite_true, Bool.and_eq_true,beq_iff_eq,eq, true_and, Bool.or_eq_true]
    by_cases h : N.Adj x a
    · exact .inl ((kept s N old.symm).mpr h.symm)
    exact .inr (bne_iff_ne.mpr (e.injective.ne (t.signs ha h)))
  · have ac : (if k then retained M N x else e (r x) == e (r a)) = true ↔ N.Adj x a := by
      cases k
      · exact eq_of_new t e ha (fun h => cut a h (fun m => Bool.false_ne_true (atX.old.mp m)))
      exact kept s N (atX.old.mpr rfl)
    rw [single,ac,eq_of_new t e hb (fun h => cut b h atX.right),
      eq_of_new t e hc (fun h => cut c h atX.third)]
    refine ⟨?_,fun u v => atX.ab (t.unique u v),fun u w => atX.ac (t.unique u w),
      fun v w => atX.bc (t.unique v w)⟩
    obtain ⟨y,h⟩ := not_forall_not.mp full
    rcases (atX.neighbours y).mp (t.sub h) with rfl|rfl|rfl <;> tauto

/-- At least one new edge incident to this patch is outside the phase cut.
The matching elsewhere can change arbitrarily. Only the 66 centres need
to be covered by the new matching. -/
theorem beyond (s : State G M q) (t : State G N r) (v : ℕ → V)
    (geometry : patch (fun x a b c k => At G M (v x) (v a) (v b) (v c) k))
    (full : ∀ x < 66, ¬Free N (v x)) :
    ∃ x < 66, ∃ y, N.Adj (v x) y ∧ ¬M.Adj (v x) y ∧ r (v x) ≠ r y := by
  classical
  by_contra! cut
  let e : F2 ≃ Bool := Fintype.equivOfCardEq (by decide)
  have ids : patch (fun x _ _ _ _ => x < 66) := by
    unfold patch
    repeat' first | apply And.intro | decide
  have combined := collect ids geometry
  apply impossible (fun x => e (r (v x))) (fun x => retained M N (v x))
  refine map (fun x a b c k h => ?_) combined
  exact Bool.and_eq_true _ _ |>.mpr (read s t e h.2 (full _ h.1) (cut x h.1))

end
end FourColor.Augment.Prefix
