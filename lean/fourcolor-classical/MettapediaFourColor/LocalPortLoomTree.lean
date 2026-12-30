import MettapediaFourColor.LocalPortLoomPalette

/-!
# Two-colour forests as witnesses for a closed class
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {t u : V → Colour} {h : Axis}

/-- Go to a parent until reaching the designated representative.
A root can be its own parent. -/
def ascend (f : V → V) : ℕ → V → V
  | 0, i => i
  | n+1, i => ascend f n (f i)

def Aligned (H : SimpleGraph V) (t u : V → Colour) (h : Axis) (f : V → V)
    (r : Fin 3 → V) (depth : ℕ) : Prop :=
  Within h t u ∧
  ∀ i, (f i = i ∨ (H.Adj i (f i) ∧ t (f i) = mate h (t i))) ∧
    ascend f depth i = r (mark h t u i)

theorem Aligned.tied {g : Colour → Ink} {s : Ink} {f : V → V} {r : Fin 3 → V} {depth : ℕ}
    (a : Aligned H t u h f r depth) (ax : ∀ a, g (mate h a) = g a + s) (i : V) :
    (Vertex.chains H (g ∘ t) s).Reachable i (r (mark h t u i)) := by
  rw [← (a.2 i).2]
  suffices ∀ k j, (Vertex.chains H (g ∘ t) s).Reachable j (ascend f k j) from this depth i
  intro k
  induction k with
  | zero => exact fun _ => .rfl
  | succ k ih =>
    intro j
    rw [ascend]
    apply Reachable.trans _ (ih _)
    rcases (a.2 j).1 with e | ⟨e,b⟩
    · rw [e]
    · apply Adj.reachable
      refine ⟨e,?_⟩
      simp only [Function.comp_apply,b,ax]
      exact (show ∀ x y : Ink, x + (x + y) = y by decide +kernel) _ _

theorem Aligned.successor {u' : Axis → V → Colour} {p q : V → Ink} {s : Ink}
    (a : ∀ h, ∃ f r k, Aligned H t (u' h) h f r k)
    (ok : Vertex.Proper H p) (e : Phase H p q s) (d : Represents t p) :
    Represents t q ∨ ∃ h, Represents (u' h) q := by
  obtain ⟨g,inj,rfl⟩ := d
  obtain ⟨h,ax⟩ := direction inj e.1
  obtain ⟨f,r,k,cert⟩ := a h
  let δ := diff (g ∘ t) q
  have two (i : V) : δ i = 0 ∨ δ i = s :=
    (show ∀ a b x : Ink, a = b ∨ a + x = b → a + b = 0 ∨ a + b = x by
      decide +kernel) _ _ _ (e.2.2 i)
  have read : ∀ i, δ i = ![δ (r 0), δ (r 1), δ (r 2)] (mark h t (u' h) i) := by
    intro i
    have eq : ![δ (r 0), δ (r 1), δ (r 2)] = δ ∘ r := by
      funext j
      fin_cases j <;> rfl
    rw [eq]
    exact e.constant ok (cert.tied ax i)
  exact (classify inj ax cert.1 (two _) (two _) (two _) read).imp_right fun v => ⟨h,v⟩

theorem represents_stable {J : Type} {p q : V → Ink} {s : Ink}
    {row : J → V → Colour} {next : J → Axis → J}
    (table : ∀ j h, ∃ f r k, Aligned H (row j) (row (next j h)) h f r k)
    (ok : Vertex.Proper H p) (e : Phase H p q s) (d : ∃ j, Represents (row j) p) :
    ∃ j, Represents (row j) q := by
  obtain ⟨j,w⟩ := d
  rcases Aligned.successor (u' := fun h => row (next j h)) (table j) ok e w with b|⟨h,b⟩
  · exact ⟨j,b⟩
  · exact ⟨next j h,b⟩

end
end FourColor.Augment.Local.Port.Vertex.Loom
