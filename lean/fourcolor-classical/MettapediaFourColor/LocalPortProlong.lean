import MettapediaFourColor.LocalPortRestrict

/-!
# Prolonging any proper boundary word

Avoid one reserved colour on every new vertex. The first new
vertex avoids both old ends as well. Later ones need only alternate
two colours which avoid the reserved colour and the right end.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k l : ℕ} [NeZero k] [NeZero l] {W : Type} {H : SimpleGraph W} {z : Fin k → W}
namespace Insertion
variable (I : Insertion k l)
open Fin.NatCast

theorem boundary (j : Fin l) :
    (I.block (j+1) = I.block j ∧ I.pos (I.block (j+1)) ≠ j+1) ∨
    (I.block (j+1) = I.block j + 1 ∧ I.pos (I.block (j+1)) = j+1) := by
  let i := I.block j
  obtain ⟨le,lt⟩ := (I.bounds i j).mp rfl
  by_cases h : j.val + 1 = I.finish i
  · have eq : I.pos (i+1) = j+1 := by
      rw [← (I.limits i).2.2,← h,Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self]
    have e : I.block (j+1) = i+1 := by rw [← eq,I.left]
    exact .inr ⟨e, by rw [e,eq]⟩
  have t : j.val + 1 < l := lt_of_lt_of_le (by omega) (I.limits i).2.1
  have s : (j+1).val = j.val + 1 := by
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt t]
  have e : I.block (j+1) = i := (I.bounds _ _).mpr ⟨by omega,by omega⟩
  left
  exact ⟨e,by rw [e]; omega⟩

private theorem spare (a b c : Ink) :
    ∃ x y : Ink, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ y ≠ a ∧ y ≠ c ∧ x ≠ y := by
  revert a b c
  decide +kernel

theorem prolong_avoiding (a : Ink) (w : Word k) (ok : Proper w) :
    ∃ v : Word l, Proper v ∧ v ∘ I.pos = w ∧
      ∀ j, v j = a ↔ ∃ i, w i = a ∧ I.pos i = j := by
  choose x y side using fun i : Fin k => spare a (w i) (w (i+1))
  let extra := fun i (j : Fin l) => if j.val % 2 ≠ (I.pos i).val % 2 then x i else y i
  let v := fun j => if I.pos (I.block j) = j then w (I.block j) else extra (I.block j) j
  have avoid (i) (j : Fin l) : extra i j ≠ a ∧ extra i j ≠ w (i+1) := by
    obtain ⟨h,_,b,c,d,_⟩ := side i
    unfold extra
    split
    · exact ⟨h,b⟩
    exact ⟨c,d⟩
  have old : v ∘ I.pos = w := by funext i; simp [v,I.left]
  refine ⟨v,?_,old,?_⟩
  · intro j
    rcases I.boundary j with ⟨e,ne⟩|⟨e,eq⟩
    · have h : j.val + 1 < l := by
        by_contra! h
        have z : j + 1 = 0 := by
          apply Fin.ext
          rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,show j.val + 1 = l by omega,Nat.mod_self]
          rfl
        rw [z,← I.first,I.left] at ne
        exact ne rfl
      have s : (j+1).val = j.val + 1 := by
        rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt h]
      change v j ≠ v (j+1)
      unfold v
      rw [ite_eq_right ne,e]
      split
      next old =>
        unfold extra
        rw [old,s,ite_eq_left (by omega)]
        exact (side _).2.1.symm
      have d := (side (I.block j)).2.2.2.2.2
      unfold extra
      rw [s]
      split <;> split
      · omega
      · exact d
      · exact d.symm
      · omega
    · unfold v
      rw [ite_eq_left eq,e]
      split
      · exact ok _
      exact (avoid _ _).2
  intro j
  constructor
  · intro h
    unfold v at h
    split at h
    next e => exact ⟨_,h,e⟩
    exact False.elim ((avoid _ _).1 h)
  rintro ⟨i,h,rfl⟩
  exact (congrFun old i).trans h

theorem prolong (w : Word k) (ok : Proper w) :
    ∃ v : Word l, Proper v ∧ v ∘ I.pos = w := by
  obtain ⟨v,p,e,_⟩ := I.prolong_avoiding 0 w ok
  exact ⟨v,p,e⟩

/-- Every-entry repair descends through a boundary insertion. The
entire old graph survives the restriction. -/
theorem shorter {P : Word k → Prop} {Q : Word l → Prop}
    (erase : ∀ w, Q w → P (w ∘ I.pos)) (law : ∀ v, Proper v → Reaches Q v) :
    ∀ w, Proper w → Reaches P w := by
  intro w ok
  obtain ⟨v,p,rfl⟩ := I.prolong w ok
  exact I.reach erase p (law v p)

end Insertion
end
end FourColor.Augment.Local.Port.Dual
