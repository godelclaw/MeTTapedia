import MettapediaFourColor.LocalPortEndPins

/-!
# A sufficient precolouring test with no bound on the number of pins

The pins need a proper colouring which gives one name to the high
neighbours of each low vertex and never gives the same name to
the three pins of a displayed path. The whole assignment extends.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : V → Prop} {x y z a b c : V} {t : V → Fin 3}

theorem without_pins (s : Small G H) (short : ShortFree G) :
    (rest G H).Colorable 3 := by
  classical
  apply Mettapedia.GraphTheory.SubcubicThreeColouring.colourable
  · intro i
    suffices bound : (rest G H).degree i ≤ 3 from
      (degree_instance_independent (G := rest G H) i _ _).trans_le bound
    rw [← card_neighborFinset_eq_degree]
    by_cases h : H i
    · have eq : (rest G H).neighborFinset i = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun _ m =>
          ((mem_neighborFinset _ _ _).mp m).2.1 h
      rw [eq,Finset.card_empty]
      decide
    have sub : (rest G H).neighborFinset i ⊆ G.neighborFinset i :=
      fun _ m => (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp m).1
    exact (Finset.card_le_card sub).trans
      ((card_neighborFinset_eq_degree _ _).trans_le (s _ h))
  intro t h
  obtain ⟨i,u,j,v,d⟩ := Finset.one_lt_card.mp (show 1 < t.card by rw [h.card_eq]; decide)
  have size : 0 < ((t.erase i).erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨d.symm,v⟩),
      Finset.card_erase_of_mem u,h.card_eq]
    decide
  obtain ⟨k,w⟩ := Finset.card_pos.mp size
  obtain ⟨r,o,w⟩ := (show k ≠ j ∧ k ≠ i ∧ k ∈ t by simpa only [Finset.mem_erase] using w)
  exact short.three (h.isClique u v d).1 (h.isClique u w o.symm).1 (h.isClique v w r.symm).1

theorem obstruction (s : Small G H) (short : ShortFree G) (p : Pins G H t)
    (fail : ¬ Extends G H t) :
    ∃ a b c x y z, Triple G H a b c x y z ∧ t a = t b ∧ t b = t c := by
  obtain ⟨q⟩ := without_pins s short
  apply three_pins short p
  apply forced_run (room s t) _ q
  · intro i j mi mj e
    exact q.valid ⟨e,mem_low.mp mi,mem_low.mp mj⟩
  · exact fun col => fail ((compatible p).mpr col)
  intro i _
  rw [option_size]
  split <;> decide

theorem fill_pins (s : Small G H) (short : ShortFree G) (p : Pins G H t)
    (test : ∀ ⦃a b c x y z⦄, Triple G H a b c x y z → t a = t b → t b ≠ t c) :
    Extends G H t := by
  by_contra fail
  obtain ⟨_,_,_,_,_,_,w,d,e⟩ := obstruction s short p fail
  exact test w d e

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
