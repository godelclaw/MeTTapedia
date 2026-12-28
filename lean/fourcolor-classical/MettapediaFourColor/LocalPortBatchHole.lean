import MettapediaFourColor.LocalPortBatchOdd

/-!
# A single missing vertex and the two odd paths
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)

namespace Batch
variable {W : Type} {G H : SimpleGraph W} {p q r : W → Ink} {d e : Ink} {b : W → F2}

abbrev Hole (G : SimpleGraph W) (x : W) := Outside G (· = x)
def Target (G : SimpleGraph W) (x : W) (b : W → F2) (s : F2) (i : W) :=
  G.Adj x i ∧ b i = s
def OddPair (G : SimpleGraph W) (x : W) (b : W → F2) (s : F2) :=
  ∃ i j, Target G x b s i ∧ Target G x b s j ∧
    ∃ t : (graph (Hole G x) b).Walk i j, t.length % 2 = 1

variable {x i j : W} {s : F2}

/-- Inside a side the high bit detects the parity of any connecting walk. -/
theorem parity (t : H.Walk i j) (c : W → F2)
    (ok : ∀ ⦃u v⦄, H.Adj u v → c u ≠ c v) :
    t.length % 2 = 0 ↔ c i = c j := by
  induction t with
  | nil => simp
  | @cons i j k e t ih =>
    rw [Walk.length_cons,show (t.length + 1) % 2 = 0 ↔ ¬t.length % 2 = 0 by omega,ih]
    exact (show ∀ x y z : F2, x ≠ y → (¬y = z ↔ x = z) by decide +kernel) _ _ _ (ok e)

theorem align (h : Viable (Hole G x) b) (no : ¬ OddPair G x b s) :
    ∃ f : W → F2, (∀ ⦃u v⦄, (graph (Hole G x) b).Adj u v → f u ≠ f v) ∧
      ∀ i, Target G x b s i → f i = 0 := by
  obtain ⟨a,r⟩ := viable_iff.mp h
  let J := graph (Hole G x) b
  let change (u) := ∃ v, J.Reachable u v ∧ Target G x b s v ∧ a v = 1
  let f (u) : F2 := if change u then a u + 1 else a u
  refine ⟨f,?_,?_⟩
  · intro u v e
    have eq : change u ↔ change v := by
      constructor
      · rintro ⟨i,t,l⟩
        exact ⟨i,e.symm.reachable.trans t,l⟩
      rintro ⟨i,t,l⟩
      exact ⟨i,e.reachable.trans t,l⟩
    unfold f
    rw [eq]
    split
    · exact fun a => r e (add_right_cancel a)
    exact r e
  intro i hi
  unfold f
  split
  next t =>
    obtain ⟨j,⟨w⟩,hj,e⟩ := t
    have even : w.length % 2 = 0 := by
      have n : ¬w.length % 2 = 1 := fun k => no ⟨i,j,hi,hj,w,k⟩
      omega
    rw [(parity w a r).mp even,e]
    decide
  next t =>
    exact (show ∀ y : F2, (y = 1 → False) → y = 0 by decide +kernel)
      _ (fun k => t ⟨i,Reachable.rfl,hi,k⟩)

def moveBit (x : W) (s : F2) (b : W → F2) (i : W) := if i = x then s else b i

theorem restore_side (h : Viable (Hole G x) b) (no : ¬ OddPair G x b s) :
    Viable G (moveBit x s b) := by
  obtain ⟨f,k,t⟩ := align h no
  apply viable_iff.mpr
  refine ⟨fun i => if i = x then 1 else f i,?_⟩
  rintro i j ⟨e,g⟩
  dsimp only
  unfold moveBit at g
  by_cases a : i = x
  · subst i
    rw [ite_eq_left rfl,ite_eq_right e.ne.symm] at g
    rw [ite_eq_left rfl,ite_eq_right e.ne.symm,t _ ⟨e,g.symm⟩]
    decide
  by_cases a' : j = x
  · subst j
    rw [ite_eq_right a,ite_eq_left rfl] at g
    rw [ite_eq_right a,ite_eq_left rfl,t _ ⟨e.symm,g⟩]
    decide
  rw [ite_eq_right a,ite_eq_right a'] at g ⊢
  exact k ⟨⟨e,a,a'⟩,g⟩

end Batch
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
