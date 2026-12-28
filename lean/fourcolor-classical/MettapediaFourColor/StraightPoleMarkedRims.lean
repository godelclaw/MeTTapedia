import MettapediaFourColor.StraightPoleReservedSpace

/-!
# The two short marked rims
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}


open Fin.NatCast

theorem marked_eight (f b : Index 3 → Prop) [DecidablePred f]
    (skip : SkipTwo f) (pair : ∀ i, f i → ¬f (i+1)) (room : Reserves f b)
    {i} (m : b i) : (Finset.univ.filter f).card ≤ 1 := by
  obtain ⟨p,q,r,s,t,_⟩ := room _ m
  have inside {j} (h : j ∈ Finset.univ.filter f) : j = i+4 ∨ j = i+5 ∨ j = i+6 := by
    have := (by decide +kernel : ∀ i j : Fin 8, j = i-1 ∨ j = i ∨ j = i+1 ∨ j = i+2 ∨
      j = i+3 ∨ j = i+4 ∨ j = i+5 ∨ j = i+6) i j
    have u := (Finset.mem_filter.mp h).2
    rcases this with e|e|e|e|e|e
    all_goals first | exact e | subst j; contradiction
  have a := pair (i+4)
  have c := pair (i+5)
  have d := skip (i+4)
  rw [show i+4+1 = i+5 by abel] at a
  rw [show i+5+1 = i+6 by abel] at c
  rw [show i+4+2 = i+6 by abel] at d
  apply Finset.card_le_one.mpr
  intro j u k v
  have x := (Finset.mem_filter.mp u).2
  have y := (Finset.mem_filter.mp v).2
  rcases inside u with rfl|rfl|rfl <;> rcases inside v with rfl|rfl|rfl <;>
    first | rfl | exact (a x y).elim | exact (a y x).elim | exact (c x y).elim |
      exact (c y x).elim | exact (d x y).elim | exact (d y x).elim

theorem marked_nine (f b : Index 4 → Prop) [DecidablePred f]
    (skip : SkipTwo f) (room : Reserves f b) {i} (m : b i) :
    (Finset.univ.filter f).card ≤ 2 := by
  obtain ⟨p,q,r,s,t,_⟩ := room _ m
  let pick (j : Index 4) := if f j then j else j+2
  have mem (j w) (hw : f w) (e : w = j ∨ w = j+2) : w = pick j := by
    unfold pick
    rcases e with rfl|rfl
    · rw [ite_eq_left hw]
    rw [ite_eq_right (fun k => skip j k hw)]
  have sub : Finset.univ.filter f ⊆ {pick (i+4),pick (i+5)} := by
    intro j h
    have u := (Finset.mem_filter.mp h).2
    have := (by decide +kernel : ∀ i j : Fin 9, j = i-1 ∨ j = i ∨ j = i+1 ∨ j = i+2 ∨
      j = i+3 ∨ (j = i+4 ∨ j = i+4+2) ∨ (j = i+5 ∨ j = i+5+2)) i j
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases this with e|e|e|e|e|e|e
    all_goals first | exact .inl (mem _ _ u e) | exact .inr (mem _ _ u e) | subst j; contradiction
  exact (Finset.card_le_card sub).trans
    ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]))

end
end FourColor.Augment.Local.Straight.Surround
