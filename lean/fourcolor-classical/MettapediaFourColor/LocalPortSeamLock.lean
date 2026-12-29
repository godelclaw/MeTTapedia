import MettapediaFourColor.LocalPortSeamChoice
import MettapediaFourColor.LocalPortExpose

/-!
# An obstruction carried by one exterior

Keep the rim colours in two rows, the seams u and hats v. An obstruction
is witnessed by an actual exterior at minimum turn count. A change at a
second hat permits trading the turn onto that hat. Both resulting rows
come from whole-component exchanges.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink}
  {n : ℕ} [NeZero n] {z : Fin (2 * n) → W} {i j : Fin n}
  {w : Word (2 * n)} {u v : Word n}

abbrev corners (w : Word (2 * n)) : Word n := w ∘ seam
abbrev hats (w : Word (2 * n)) : Word n := w ∘ hat
abbrev Bend (u : Word n) (i : Fin n) := u i ≠ u (i+1)
abbrev Near (u v : Word n) :=
  ∀ i, v i ≠ u i ∧ v i ≠ u (i+1)
abbrev FitsRim (u v x : Word n) :=
  ∀ i, x i ≠ x (i+1) ∧ x i ≠ u i ∧ x i ≠ v i ∧ x i ≠ u (i+1)

inductive Locked : Word n → Word n → Prop where
  | ofField {W : Type} [Finite W] {H : SimpleGraph W} {z : Fin (2 * n) → W} {p : W → Ink}
      (t : Tight H z p) (no : ∀ q, Vertex.Route H p q → ∀ x, ¬ Petals (q ∘ z) x) :
      Locked (corners (p ∘ z)) (hats (p ∘ z))

theorem Locked.valid (b : Locked u v) : Near u v := by
  cases b with
  | ofField t _ =>
    intro i
    have d := t.proper (seam i)
    have e := t.proper (hat i)
    rw [(edge _).1] at d
    rw [(edge _).2] at e
    exact ⟨d.symm,e⟩

theorem Locked.denies (b : Locked u v) {x : Word n} (f : FitsRim u v x) : False := by
  cases b with
  | ofField _ no => exact no _ .refl x f

theorem follows [Finite W] (t : Tight H z p)
    (no : ∀ q, Vertex.Route H p q → ∀ x, ¬ Petals (q ∘ z) x)
    (e : Vertex.Route H p q) (nr : (turns (q ∘ z)).card ≤ (turns (p ∘ z)).card) :
    Locked (corners (q ∘ z)) (hats (q ∘ z)) :=
  .ofField ⟨t.disk,t.rim,Vertex.route_proper t.ok e,
    fun _ f => nr.trans (t.least _ (e.trans f))⟩ fun _ f => no _ (e.trans f)

theorem Locked.rename (b : Locked u v) (a c : Ink) :
    Locked (Equiv.swap a c ∘ u) (Equiv.swap a c ∘ v) := by
  cases b with
  | @ofField W _ H z p t no =>
    apply follows t no (swap_route t.ok a c)
    exact Finset.card_le_card fun i hi => mem_turns.mpr fun eq =>
      mem_turns.mp hi (congrArg (Equiv.swap a c) eq)

theorem trade_count (p : Proper w) (c : i ∈ turns w) (ne : i ≠ j) :
    (turns (trade w (jump w i) (hat i) (hat j))).card ≤ (turns w).card := by
  let t := turns (trade w (jump w i) (hat i) (hat j))
  have sub : t ⊆ insert j ((turns w).erase i) := by
    intro k h
    by_cases e : j = k
    · exact Finset.mem_insert.mpr (.inl e.symm)
    have off : i ≠ k := by
      rintro rfl
      exact remove p c (.inl rfl) ne h
    exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr
      ⟨off.symm,boundary (.inl rfl) off e _ h⟩))
  exact (Finset.card_le_card sub).trans
    ((Finset.card_insert_le _ _).trans (Finset.card_lt_card (Finset.erase_ssubset c)))

/-- The opposite pair is the pair of seam colours at the chosen bend. -/
def moved (u : Word n) (i j : Fin n) (x : Word n) (f : Fin n → Fin (2 * n)) : Word n :=
  fun k => if between (hat i) (hat j) (f k)
    then Equiv.swap (u i) (u (i+1)) (x k) else x k

theorem moved_row (p : Proper w) (c : i ∈ turns w) (f : Fin n → Fin (2 * n)) :
    trade w (jump w i) (hat i) (hat j) ∘ f =
      moved (corners w) i j (w ∘ f) f := by
  funext k
  simp only [Function.comp_apply,trade,moved,corners]
  by_cases a : between (hat i) (hat j) (f k)
  · simp only [a,true_and,ite_true, jump]
    exact (show ∀ x y h r : Ink, x ≠ y → bit (x+y) x ≠ bit (x+y) h →
        (if bit (x+y) r ≠ bit (x+y) h then r+(x+y) else r) = Equiv.swap x y r
        by decide +kernel) _ _ _ _ (mem_turns.mp c) (split p c).1
  simp only [a,false_and,ite_false]

abbrev Slide (u v : Word n) (i j : Fin n) :=
  Locked (moved u i j u seam) (moved u i j v hat)

theorem Locked.switch (b : Locked u v) (c : Bend u i) :
    ∃ r, Locked u r ∧ r i ≠ v i ∧ ∀ j, i ≠ j → r j ≠ v j →
      ¬ Bend u j ∧ v j ≠ u i ∧ v j ≠ u (i+1) ∧
      r j = v j + (u i + u (i+1)) ∧ Slide u v i j := by
  cases b with
  | @ofField W _ H z p t no =>
    have on : i ∈ turns (p ∘ z) := mem_turns.mpr c
    let q := swivel H p z i
    have e : Vertex.Route H p q := swivel_path on
    have sq : corners (q ∘ z) = corners (p ∘ z) := funext (t.keeps on)
    have next : Locked (corners (q ∘ z)) (hats (q ∘ z)) :=
      .ofField (t.later e (t.keeps on)) fun _ f => no _ (e.trans f)
    rw [sq] at next
    refine ⟨_,next,swivel_here on,?_⟩
    intro j ne diff
    have h : (thread H p z i).Reachable (z (hat i)) (z (hat j)) :=
      Classical.byContradiction fun g => diff (ite_eq_right fun e => (g e).elim)
    have seen := linked_bit (p := p) h
    obtain ⟨_,off,_⟩ := t.hit on (.inl rfl) ne h
    obtain ⟨a,d⟩ := split t.proper on
    obtain ⟨r,path,word⟩ := t.disk.trade t.ok (active on) h
    have l := follows t no path (word.symm ▸ trade_count t.proper on ne)
    rw [word] at l
    unfold corners hats at l
    rw [moved_row t.proper on, moved_row t.proper on] at l
    exact ⟨mt mem_turns.mpr off, fun e => a ((congrArg _ e.symm).trans seen),
      fun e => d ((congrArg _ e.symm).trans seen),ite_eq_left h,l⟩

end
end FourColor.Augment.Local.Port.Dual.RingWalk
