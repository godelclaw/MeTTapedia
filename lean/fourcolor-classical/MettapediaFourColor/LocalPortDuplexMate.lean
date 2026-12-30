import MettapediaFourColor.LocalPortTallyEdge

/-!
# Two fields at each sign leave only one possible companion
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}
  {C : Set W} [Fintype W]

theorem two {U : Type} {s : Finset U} {u : U} (h : s.card = 2) (m : u ∈ s) :
    ∃ v ∈ s, v ≠ u ∧ ∀ w ∈ s, w ≠ u → w = v := by
  obtain ⟨i,j,n,rfl⟩ := Finset.card_eq_two.mp h
  simp only [Finset.mem_insert,Finset.mem_singleton] at *
  rcases m with rfl|rfl
  · refine ⟨j,?_,?_,?_⟩ <;> grind
  refine ⟨i,?_,?_,?_⟩ <;> grind

variable [G.LocallyFinite] {R : Data G}

structure Small (G : SimpleGraph W) [G.LocallyFinite] (R : Data G) (x : W)
    (z : Fin 5 → W) (S : Finset (W → Ink)) : Prop extends Law G R x z S where
  size : S.card = 1920

theorem Small.half (l : Small G R x z S) (m : Names a b c d) (t : Ink) {n : ℕ} (u : n < 2) :
    (slice G x S z a b c d t n).card = 2 := by
  have k := total l.toLaw m t
  rw [l.size,split_rows G,signs l.toLaw m] at k
  interval_cases n
  · rw [signs l.toLaw m]; omega
  omega

/-- All hidden switches must go to the very same field. -/
theorem mate (l : Small G R x z S) (hp : p ∈ S) (m : Readout p z a b c d) :
    ∃ q, q ≠ p ∧ ∀ e f, e ≠ f → ∀ C ∈ away G x (sites x p e f), trade p e f C = q := by
  have h := l.half m.toNames (p x) (show sign G x p a < 2 from Nat.mod_lt _ (by decide))
  have b := (mem_slice (G := G)).mpr ⟨hp,rfl,m,(rfl : sign G x p a = _)⟩
  obtain ⟨q,_,u,v⟩ := two h b
  exact ⟨q,u,fun e f ne C s => v _ (internal l.toLaw b s ne)
    (changes (Finset.mem_filter.mp s).1 ne)⟩

omit [G.LocallyFinite] in
theorem possible (diff : q i ≠ p i)
    (v : ∀ C ∈ away G x (sites x p e f), trade p e f C = q) :
    hidden G x p e f = 0 ∨ hidden G x p e f = 1 ∧
      (p i = e ∧ q i = f ∨ p i = f ∧ q i = e) := by
  have k (C) (h : C ∈ away G x (sites x p e f)) :
      piece G (sites x p e f) i = C ∧ (p i = e ∧ q i = f ∨ p i = f ∧ q i = e) := by
    have d := congrFun (v C h) i
    have hi : i ∈ C := by
      by_contra r
      exact diff (d.symm.trans (ite_eq_right r))
    obtain ⟨t,u⟩ := locate (Finset.mem_filter.mp h).1 hi
    refine ⟨u,?_⟩
    rw [trade,ite_eq_left hi] at d
    rcases t.2 with m|m
    · rw [m,Equiv.swap_apply_left] at d
      exact .inl ⟨m,d.symm⟩
    rw [m,Equiv.swap_apply_right] at d
    exact .inr ⟨m,d.symm⟩
  by_cases z : hidden G x p e f = 0
  · exact .inl z
  obtain ⟨C,m⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero z)
  refine .inr ⟨Finset.card_eq_one.mpr ⟨C,?_⟩,(k C m).2⟩
  ext D
  rw [Finset.mem_singleton]
  exact ⟨fun h => (k D h).1.symm.trans (k C m).1,fun e => e.symm ▸ m⟩

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
