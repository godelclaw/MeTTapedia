import MettapediaFourColor.LocalPortTallyTurn
import MettapediaFourColor.LocalPortTallyNames
import MettapediaFourColor.LocalPortTallyPairs

/-!
# Five moves exchange the two signs at the same named rim
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}

variable [Fintype W]

variable [G.LocallyFinite] {R : Data G}

variable {t : Ink} {n k : ℕ}

theorem advance (l : Law G R x z S) (a b c d t : Ink) (sum : n + k = 1) :
    (slice G x S z a b c d t n).card ≤ (slice G x S (turn z) c d b a t k).card := by
  refine Finset.card_le_card_of_injOn (rotor G x z a c) ?_ (return_rotor G x z a c).injective.injOn
  intro p hp
  obtain ⟨h,f,r,s⟩ := mem_slice.mp hp
  have v : sites x p a c (z 0) := ⟨(l.ring.center _).ne.symm,.inl r.first⟩
  have g : rotor G x z a c p ∈ S :=
    along l.closed h (trading (l.closed.good p h) (present G v) r.ac)
  have m := transfer r l.ring (tight l h r)
  apply mem_slice.mpr
  refine ⟨g,(fixed_x (present G v)).trans f,m,?_⟩
  have y := (parity l.turn g m).left
  have h' : sign G x (rotor G x z a c p) b = sign G x p b := saved r.ab.symm r.bc
  rw [h',(parity l h r).gap,s] at y
  exact Nat.add_left_cancel (y.trans sum.symm)

omit [G.LocallyFinite] in
theorem relabel {a' b' c' d' t' : Ink} (l : Locked G x z S)
    (m : Names a b c d) (r : Names a' b' c' d') (n : ℕ) :
    (slice G x S z a b c d t n).card ≤ (slice G x S z a' b' c' d' t' n).card := by
  obtain ⟨u,rfl,rfl,rfl,rfl⟩ := permute m r
  refine Finset.card_le_card_of_injOn (change x u t') ?_ ?_
  · intro p h
    obtain ⟨hp,hh⟩ := Finset.mem_filter.mp (show p ∈ slice G x S z a b c d t n from h)
    exact Finset.mem_filter.mpr ⟨change_row l hp u,(change_sign _ _ _ _ _ _).trans hh⟩
  intro p h q j eq
  exact change_inj x u t' ((mem_slice.mp h).2.1.trans (mem_slice.mp j).2.1.symm) eq

theorem around (l : Law G R x z S) (m : Names a b c d) (t : Ink) (u : n + k = 1) :
    (slice G x S z a b c d t n).card ≤ (slice G x S z a b c d t k).card := by
  have v : k + n = 1 := (add_comm _ _).trans u
  have w := (advance l a b c d t u).trans ((advance l.turn c d b a t v).trans
    ((advance l.turn.turn b a d c t u).trans ((advance l.turn.turn.turn d c a b t v).trans
      (advance l.turn.turn.turn.turn a b c d t u))))
  rw [turn_five] at w
  exact w.trans (relabel l.toLocked m.cdab.abdc m k)

theorem signs (l : Law G R x z S) (m : Names a b c d) (t : Ink) :
    (slice G x S z a b c d t 0).card = (slice G x S z a b c d t 1).card :=
  le_antisymm (around l m t rfl) (around l m t rfl)

theorem split_rows (G : SimpleGraph W) (x : W) (S : Finset (W → Ink)) (z : Fin 5 → W)
    (a b c d t : Ink) :
    (rows S x z a b c d t).card =
      (slice G x S z a b c d t 0).card + (slice G x S z a b c d t 1).card := by
  unfold slice
  rw [← Finset.card_filter_add_card_filter_not (s := rows S x z a b c d t)
    (fun p => sign G x p a = 0)]
  congr 2
  ext p
  simp only [Finset.mem_filter, sign]
  apply and_congr_right
  intro
  omega

/-- All five labels and the unused label at x are fixed. Every
permanent vacancy has multiplicity divisible by four. -/
theorem four (l : Law G R x z S) (m : Names a b c d) (t : Ink) :
    4 ∣ (rows S x z a b c d t).card := by
  have k := one_even l m t
  rw [split_rows G,signs l m]
  omega

end
end FourColor.Augment.Local.Port.Vertex.Tally
