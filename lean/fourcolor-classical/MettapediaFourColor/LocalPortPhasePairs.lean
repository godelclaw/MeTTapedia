import MettapediaFourColor.LocalPortPhaseCompare

/-!
# When two conflicts can pay for one another

The criterion on four endpoints includes both possible orientations
of the second edge. Connectedness of each individual pair is optional.
All paths live in the same graph of allowed changes.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} {F : SimpleGraph V} {x y u v : V}

def Pairing (F : SimpleGraph V) (x y u v : V) :=
  (F.Reachable x y ∧ F.Reachable u v) ∨
  (F.Reachable x u ∧ F.Reachable y v) ∨
  (F.Reachable x v ∧ F.Reachable y u)

variable [Fintype V]

variable {a : Ink}

def ends (a : Ink) (x y : V) := pin x a + pin y a

theorem read_pin (F : SimpleGraph V) (i x : V) :
    (∑ j, if F.Reachable i j then pin x a j else 0) =
    if F.Reachable i x then a else 0 := by
  rw [Finset.sum_eq_single x]
  · simp [pin]
  · intro j _ ne
    simp [pin,ne]
  simp

private theorem both (p : Prop) [Decidable p] (a b : Ink) :
    (if p then a+b else 0) = (if p then a else 0) + (if p then b else 0) := by
  split <;> simp

theorem sees (F : SimpleGraph V) (i x y : V) :
    (∑ j, if F.Reachable i j then ends a x y j else 0) =
    if (F.Reachable i x ↔ F.Reachable i y) then 0 else a := by
  simp only [ends,Pi.add_apply,both,Finset.sum_add_distrib,read_pin]
  by_cases l : F.Reachable i x <;> by_cases b : F.Reachable i y <;>
    simp [l,b]

theorem one_iff (nz : a ≠ 0) : Balanced F (ends a x y) ↔ F.Reachable x y := by
  constructor
  · intro h
    have q := h x
    rw [sees] at q
    split at q
    · exact (by assumption : F.Reachable x x ↔ F.Reachable x y).mp (.refl _)
    exact False.elim (nz q)
  intro w i
  rw [sees,ite_eq_left (show F.Reachable i x ↔ F.Reachable i y from
    ⟨(·.trans w),(·.trans w.symm)⟩)]

theorem join {r s : V → Ink} (a : Balanced F r) (b : Balanced F s) :
    Balanced F (r + s) := by
  intro i
  simp only [Pi.add_apply,both,Finset.sum_add_distrib,a i,b i,add_zero]

theorem two_iff (nz : a ≠ 0) : Balanced F (ends a x y + ends a u v) ↔ Pairing F x y u v := by
  constructor
  · intro h
    have test (i) :
        (F.Reachable i x ↔ F.Reachable i y) ↔ (F.Reachable i u ↔ F.Reachable i v) := by
      have k := h i
      simp only [Pi.add_apply,both,Finset.sum_add_distrib,sees,ink_zero] at k
      split at k <;> split at k <;> tauto
    by_cases hxy : F.Reachable x y
    · left
      exact ⟨hxy,((test u).mp ⟨(·.trans hxy),(·.trans hxy.symm)⟩).mp (.refl _)⟩
    have xor := mt (test x).mpr (fun h => hxy (h.mp (.refl _)))
    have xor' := mt (test y).mpr (fun h => hxy (h.mpr (.refl _)).symm)
    right
    by_cases a : F.Reachable x u
    · have off : ¬F.Reachable y u := fun h => hxy (a.trans h.symm)
      exact .inl ⟨a,Classical.byContradiction fun n => xor' (iff_of_false off n)⟩
    have b : F.Reachable x v := Classical.byContradiction fun n => xor (iff_of_false a n)
    have off : ¬F.Reachable y v := fun h => hxy (b.trans h.symm)
    exact .inr ⟨b,Classical.byContradiction fun n => xor' (iff_of_false n off)⟩
  rintro (⟨l,r⟩|⟨l,r⟩|⟨l,r⟩)
  · exact join ((one_iff nz).mpr l) ((one_iff nz).mpr r)
  · rw [show ends a x y + ends a u v = ends a x u + ends a y v by unfold ends; ac_rfl]
    exact join ((one_iff nz).mpr l) ((one_iff nz).mpr r)
  rw [show ends a x y + ends a u v = ends a x v + ends a y u by unfold ends; ac_rfl]
  exact join ((one_iff nz).mpr l) ((one_iff nz).mpr r)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase
