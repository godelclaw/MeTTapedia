import MettapediaFourColor.LocalPortBendCount

/-!
# A nearest change at a heptagon has no remote tail

If just x moves forwards, at most seven neighbours and one
adjacent reverse change leave exactly three neighbours on each
unchanged side. Synchronising these three suffices to move x
and its one changing neighbour, without any further change.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

variable {x y k w s t : W} {a : Bool} {d : W → F2} {r : Fin 3 → W}

variable {u m o l : W}

theorem triple {n : ℕ} [NeZero n] {v : Fin n → W} (h : Swap H z a b c x y)
    (disk : Divides H z) (wheel : Wheel H x v) (size : n ≤ 7) (adj : H.Adj x y) :
    ∃ r : Fin 3 → W, Apart H b r ∧ (∀ j, b (r j) = code (!a)) ∧
      ∀ i, H.Adj x i → c i = code (!a) → ∃ j, r j = i := by
  obtain ⟨i,rfl⟩ := wheel.cover _ adj
  have mem : i ∈ changes v b c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun eq => distinct a (h.cy.symm.trans (eq.symm.trans h.by'))⟩
  let S := slots v c b (!a)
  have sz : Fintype.card (↥S) = 3 := by
    have := budget v a b c
    have L := h.toPivot.three disk wheel
    have R := h.toPivot.rev.three disk wheel
    have n := Finset.card_pos.mpr (show (changes v b c).Nonempty from ⟨i,mem⟩)
    rw [Fintype.card_coe]
    unfold S
    omega
  let e := Fintype.equivFinOfCardEq sz
  let r (j : Fin 3) := v (e.symm j).val
  have cover (j) (ed : H.Adj x j) (eq : c j = code (!a)) : ∃ t, r t = j := by
    obtain ⟨k,rfl⟩ := wheel.cover _ ed
    have s : k ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,eq,h.toPivot.rev.stay _ ed.ne.symm eq⟩
    exact ⟨e ⟨k,s⟩,by simp [r]⟩
  exact ⟨r,(h.rev.routes disk r cover).separate,
    fun j => (Finset.mem_filter.mp (e.symm j).property).2.2,cover⟩

theorem equalize (ok : Viable H b) (sep : Apart H b r) (same : ∀ i, b (r i) = code a) :
    ∃ p, Lift H b p ∧ ∀ i, p (r i) = p (r 0) := by
  obtain ⟨q,hq⟩ := ok
  have ne {i j} (e : i ≠ j) : ¬ (graph H b).Reachable (r i) (r j) :=
    fun path => e (sep _ _ path)
  obtain ⟨q₁,h₁,e₁,_⟩ := align hq ((same 1).trans (same 0).symm) (ne (by decide))
  obtain ⟨q₂,h₂,e₂,keep⟩ := align h₁ ((same 2).trans (same 0).symm) (ne (by decide))
  refine ⟨q₂,h₂,fun i => ?_⟩
  fin_cases i
  · rfl
  · exact (keep _ (ne (show (2 : Fin 3) ≠ 1 by decide))).trans
      (e₁.trans (keep _ (ne (show (2 : Fin 3) ≠ 0 by decide))).symm)
  exact e₂


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
