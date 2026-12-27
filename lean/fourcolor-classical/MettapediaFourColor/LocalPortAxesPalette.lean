import MettapediaFourColor.LocalPortAxes

/-!
# Changing the palette preserves the axis rule
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Axes

variable {w : Word 6} {x y a : Ink}

theorem full_iff : Full (fix x y ∘ w) ↔ Full w := by
  constructor
  · intro h c
    obtain ⟨i,e⟩ := h (fix x y c)
    exact ⟨i,fix_inj x y e⟩
  intro h c
  obtain ⟨d,rfl⟩ := fix_surj x y c
  obtain ⟨i,e⟩ := h d
  exact ⟨i,congrArg (fix x y) e⟩

theorem cost_fix : cost (fix x y ∘ w) = cost w := by
  simp only [cost,Done,Last,First,Axis,full_iff,Function.comp_apply,(fix_inj _ _).eq_iff]

theorem bit_iff (nz : a ≠ 0) (s t : Ink) :
    bit (shift x y a) (fix x y s) = bit (shift x y a) (fix x y t) ↔ bit a s = bit a t := by
  revert x y a s t
  decide +kernel

theorem shift_add (x y a t : Ink) : fix x y (t+a) = fix x y t + shift x y a := by
  revert x y a t
  decide +kernel

theorem unname {i : Fin 6} (rule : Rule (fix x y ∘ w) (shift x y a) i) : Rule w a i := by
  have nz : a ≠ 0 := by
    rintro rfl
    exact rule.1 (by simp [shift])
  have turns (j) : Turn w a j → Turn (fix x y ∘ w) (shift x y a) j :=
    fun t e => t ((bit_iff (x := x) (y := y) nz _ _).mp e)
  refine ⟨nz,fun e => rule.2.1 ((bit_iff nz _ _).mpr e),?_⟩
  intro j ne turn
  obtain ⟨r,h,l⟩ := rule.2.2 j ne (turns j turn)
  refine ⟨r,?_,?_⟩
  · simpa only [Short,Touch,Function.comp_apply,bit_iff nz] using h
  have eq : change (fix x y ∘ w) (shift x y a) i j r = fix x y ∘ change w a i j r := by
    funext k
    simp only [change,Touch,Function.comp_apply,bit_iff nz,apply_ite (fix x y),shift_add]
  rwa [eq,cost_fix,cost_fix] at l

theorem choose {w : Word 6} (ok : Proper w) (need : ¬Done w) :
    ∃ a : Ink, ∃ i : Fin 6, Rule w a i := by
  let t := fix (w 0) (w 1) ∘ w
  have f : Full w := Classical.byContradiction fun h => need (.inl h)
  obtain ⟨good,cov,x,y,_⟩ := fixed_word w ok f
  have eq : ![0,(0,1),t 2,t 3,t 4,t 5] = t := by
    funext j
    fin_cases j
    · exact x.symm
    · exact y.symm
    all_goals rfl
  have h := named (t 2) (t 3) (t 4) (t 5)
  dsimp only at h
  rw [eq] at h
  have n : ¬Done t := fun o => need ((zero w).mp (cost_fix.symm.trans ((zero t).mpr o)))
  obtain ⟨a,i,b⟩ := h good cov n
  have onto : Function.Surjective (shift (w 0) (w 1)) := by
    apply Finite.surjective_of_injective
    intro l r e
    exact fix_inj _ _ (add_right_cancel e)
  obtain ⟨d,rfl⟩ := onto a
  exact ⟨d,i,unname b⟩

end Axes

end
end FourColor.Augment.Local.Port.Dual.Moment
