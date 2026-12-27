import MettapediaFourColor.LocalPortSpreadArms

/-!
# One shared name on each ordinary side and two different names on a split side
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Sheets
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {x y z : V}

def dye (n : ℕ) : Ink := if n = 1 then (0,1) else if n = 2 then (1,0) else (1,1)

theorem bright (n : ℕ) : dye n ≠ 0 := by
  unfold dye
  split_ifs <;> decide +kernel

theorem dye_inj {i j : ℕ} (a : i ∈ Finset.Icc 1 3) (b : j ∈ Finset.Icc 1 3)
    (h : dye i = dye j) : i = j := by
  rw [Finset.mem_Icc] at a b
  obtain ⟨_,_⟩ := a
  obtain ⟨_,_⟩ := b
  interval_cases i <;> interval_cases j <;> first | rfl | exact absurd h (by decide +kernel)

def read (p : V → F2) (f : Place V → Place V → ℕ) (x y : V) :=
  if p x = 0 then f (.inl x) (slot p x y) else f (slot p x y) (.inl x)

variable {f : Place V → Place V → ℕ}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem offered (p : V → F2) (h : G.Adj x y) :
    (p x = 0 → offers G p (.inl x) (slot p x y)) ∧
    (p x ≠ 0 → offers G p (slot p x y) (.inl x)) :=
  ⟨fun z => (slot_iff _ _).1.mpr ⟨z,y,h,rfl⟩,
   fun z => (slot_iff _ _).2.mpr ⟨z,y,h,rfl⟩⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem inject (t : Palette (offers G p) 3 f) (a : G.Adj x y) (b : G.Adj x z)
    (h : dye (read p f x y) = dye (read p f x z)) : y = z := by
  apply slot_inj p x
  unfold read at h
  split_ifs at h with r
  · have u := (offered p a).1 r
    have v := (offered p b).1 r
    exact t.lhs u v (dye_inj (t.range u) (t.range v) h)
  have u := (offered p a).2 r
  have v := (offered p b).2 r
  exact t.rhs u v (dye_inj (t.range u) (t.range v) h)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem reverse (t : Palette (offers G p) 3 f) (a : G.Adj x y) :
    dye (read p f x y) = dye (read p f y x) ↔ p x ≠ p y := by
  by_cases e : p x = p y
  · refine iff_of_false (fun h => ?_) (not_not.mpr e)
    have s : slot p x y = slot p y x := by simp [slot,e,Sym2.eq_swap]
    unfold read at h
    rw [← e,← s] at h
    apply a.ne
    split_ifs at h with r
    · have u := (offered p a).1 r
      have v := (offered p a.symm).1 (e ▸ r)
      rw [← s] at v
      exact Sum.inl.inj (t.rhs u v (dye_inj (t.range u) (t.range v) h))
    have u := (offered p a).2 r
    have v := (offered p a.symm).2 (e ▸ r)
    rw [← s] at v
    exact Sum.inl.inj (t.lhs u v (dye_inj (t.range u) (t.range v) h))
  have o := (show ∀ x y : F2, x ≠ y → (x = 0 ↔ y ≠ 0) by decide +kernel) _ _ e
  simp only [read,slot,e,Ne.symm e,ite_false,o]
  split_ifs <;> simp_all

end Sheets

end
end FourColor.Augment.Local.Port.Height
