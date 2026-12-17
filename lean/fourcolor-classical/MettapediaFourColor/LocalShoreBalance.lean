import MettapediaFourColor.LocalShoreSwap

/-!
# Balancing an even boundary

Each colour has even excess by the parity lemma. Exchange on a
two-colour component between two ports contributing in the same
direction. This lowers the sum of absolute excesses by four.
-/
namespace FourColor.Augment.Local.Rails
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I V : Type} {G : SimpleGraph V} {f : Sym2 V → Ink}
  {C : Frame G I} {w : Word I} {a b : Dye} {i j : Port I}

def wt (w : Word I) (d : Dye) (t : Port I) : ℤ :=
  if w t = d then (if t.1 then 1 else -1) else 0

def inc (a b d : Dye) : ℤ := (if b = d then 1 else 0) - (if a = d then 1 else 0)

theorem one_shift (p : Plus a b w i) (q : Plus a b w j)
    (e : i ≠ j) (d : Dye) (t : Port I) :
    wt (trade w a b i j) d t = wt w d t + (if i = t then inc a b d else 0) +
      (if j = t then inc a b d else 0) := by
  have one (u : Port I) (m : Plus a b w u) (l : u = i ∨ u = j) :
      wt (trade w a b i j) d u = wt w d u + inc a b d := by
    unfold wt trade inc
    rw [ite_eq_left l,m]
    split_ifs <;> omega
  by_cases u : i = t
  · subst t
    simpa [e,Ne.symm e] using one i p (.inl rfl)
  by_cases v : j = t
  · subst t
    simpa [e] using one j q (.inr rfl)
  simp [u,v,Ne.symm u,Ne.symm v,wt,trade]

variable [Fintype I]

theorem sum_wt (w : Word I) (d : Dye) : ∑ t, wt w d t = excess w d := by
  simp only [Port,Fintype.sum_prod_type,Fintype.sum_bool,wt,ite_true,Bool.false_eq_true,
    ite_false,excess,number,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  split <;> simp

theorem shift_charge (p : Plus a b w i) (q : Plus a b w j)
    (e : i ≠ j) (d : Dye) :
    excess (trade w a b i j) d = excess w d + inc a b d + inc a b d := by
  classical
  rw [← sum_wt,← sum_wt]
  simp_rw [one_shift p q e]
  simp [Finset.sum_add_distrib]

def unrest (w : Word I) := ∑ d, (excess w d).natAbs

theorem calm (hi : 2 ≤ excess w a) (lo : excess w b ≤ -2)
    (p : Plus a b w i) (q : Plus a b w j) (e : i ≠ j) :
    unrest (trade w a b i j) + 4 = unrest w := by
  have n : a ≠ b := by rintro rfl; omega
  have cost (d : Dye) :
      (excess (trade w a b i j) d).natAbs + (if a = d then 2 else 0) +
        (if b = d then 2 else 0) = (excess w d).natAbs := by
    rw [shift_charge p q e]
    unfold inc
    by_cases u : a = d
    · subst d
      simp only [ite_true,ite_eq_right (Ne.symm n)]
      omega
    by_cases v : b = d
    · subst d
      simp only [ite_true,ite_eq_right n]
      omega
    simp [u,v]
  have z := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => cost d)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at z
  unfold unrest
  omega

variable [Fintype V] [DecidableRel G.Adj]

theorem normalize (g : Geometry G) (start : ∃ w, Supplies C w) :
    ∃ w, Supplies C w ∧ Balanced w := by
  classical
  let A := Finset.univ.filter (Supplies C)
  obtain ⟨w,h⟩ := start
  obtain ⟨u,v,best⟩ := A.exists_min_image unrest
    ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have s := (Finset.mem_filter.mp v).2
  refine ⟨u,s,?_⟩
  by_contra no
  obtain ⟨f,t,r⟩ := s
  obtain ⟨a,b,x,y⟩ := has_sides no
  obtain ⟨i,j,p,q,ne,path⟩ := paired g t r x y
  have l := best _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,switch g t r p q ne path⟩)
  have := excess_even g t r a
  have := excess_even g t r b
  have := calm (by omega : 2 ≤ excess u a) (by omega : excess u b ≤ -2) p q ne
  omega

end
end FourColor.Augment.Local.Rails
