import MettapediaFourColor.FiveCycleSingletons

/-!
# Two alternatives at each end of a boundary state
-/
namespace FourColor.FiveCycleChoice

open Color KempeBoundarySplit KempeMatchingChromogram
open Fin.NatCast Fin.CommRing

variable {P : List Color → Prop}

private theorem move (closed : KempeClosed P) (j : Fin 5) (nz : j ≠ 0)
    (live : P (word 0 j)) :
    ∃ k, P (word 0 k) ∧ ((j = 1 ∨ j = 3) ∧ (k = 2 ∨ k = 4) ∨
      (j = 2 ∨ j = 4) ∧ (k = 1 ∨ k = 3)) := by
  obtain ⟨_,gram,matched,all⟩ := closed _ live
  obtain ⟨m,inv,planar,fixed,exchange⟩ := KempeChromogramMatching.recover (paint 0 j) gram matched
  have one : ∀ a x : Fin 5, paint 0 a x = c1 ↔ x = 0 := by decide
  obtain ⟨u,v,w,x⟩ := parity m inv planar (fun t => (fixed t).trans (one j t))
  have choices : ∀ a : Fin 5, a ≠ 0 → a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
  have good : (j = 1 ∨ j = 3) ∧ (m j = 2 ∨ m j = 4) ∨
      (j = 2 ∨ j = 4) ∧ (m j = 1 ∨ m j = 3) := by
    rcases choices j nz with rfl | rfl | rfl | rfl
    · exact .inl ⟨.inl rfl,u⟩
    · exact .inr ⟨.inl rfl,v⟩
    · exact .inl ⟨.inr rfl,w⟩
    · exact .inr ⟨.inr rfl,x⟩
  have switched := all _ (exchange j (fun e => nz ((one j j).mp e)))
  have read : ∀ a b : Fin 5, a ≠ 0 → b ≠ 0 → b ≠ a →
      List.ofFn (KempeIntervalRepair.switch (paint 0 a) a b) = word 0 b := by decide
  have ne : m j ≠ j := fun e => nz ((one j j).mp ((fixed j).mp e))
  have nonzero : m j ≠ 0 := by
    have atZero := (fixed 0).mpr ((one j 0).mpr rfl)
    exact fun e => nz (inv.injective (e.trans atZero.symm))
  exact ⟨m j,(read j (m j) nz nonzero ne) ▸ switched,good⟩

theorem balance (closed : KempeClosed P) :
    (P (word 0 1) ∨ P (word 0 3)) ↔ (P (word 0 2) ∨ P (word 0 4)) := by
  constructor
  · intro h
    obtain ⟨j,hj,live⟩ : ∃ j, (j = 1 ∨ j = 3) ∧ P (word 0 j) :=
      h.elim (fun h => ⟨1,.inl rfl,h⟩) (fun h => ⟨3,.inr rfl,h⟩)
    obtain ⟨k,d,alt⟩ := move closed j (by rcases hj with rfl|rfl <;> decide) live
    have pairs : k = 2 ∨ k = 4 := by
      rcases alt with a | b
      · exact a.2
      have bad := b.1
      rcases hj with rfl|rfl <;> exfalso <;> revert bad <;> decide
    rcases pairs with rfl|rfl
    · exact .inl d
    · exact .inr d
  · intro h
    obtain ⟨j,hj,live⟩ : ∃ j, (j = 2 ∨ j = 4) ∧ P (word 0 j) :=
      h.elim (fun h => ⟨2,.inl rfl,h⟩) (fun h => ⟨4,.inr rfl,h⟩)
    obtain ⟨k,d,alt⟩ := move closed j (by rcases hj with rfl|rfl <;> decide) live
    have pairs : k = 1 ∨ k = 3 := by
      rcases alt with a | b
      · have bad := a.1
        rcases hj with rfl|rfl <;> exfalso <;> revert bad <;> decide
      exact b.2
    rcases pairs with rfl|rfl
    · exact .inl d
    · exact .inr d

/-- Holding a singleton fixed at i, a switch moves the other singleton
to one of its two neighbours in the remaining four-cycle. -/
theorem junction (closed : KempeClosed P) (i : Fin 5) :
    (A P (i+1) ∨ B P (i+2)) ↔ (A P i ∨ B P (i-1)) := by
  have h := balance (KempeBoundaryFan.closed_rotate closed i.val)
  rw [translate,translate,translate,translate] at h
  have laws : ∀ t : Fin 5, t+1-1 = t ∧ t+2-2 = t ∧ t+2+1 = t+3 ∧
      t-1 = t+4 ∧ t-1-2 = t+2 ∧ t-1+1 = t ∧ t ≠ t+4 ∧ t ≠ t+2 := by decide
  obtain ⟨a,b,c,d,e,f,g,j⟩ := laws i
  rw [reverse_pair closed j, reverse_pair closed g, or_comm (a := P (word (i+2) i))] at h
  unfold A B
  rw [a,b,c,e,f,d]
  exact h

end FourColor.FiveCycleChoice
