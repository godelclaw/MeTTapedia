import MettapediaFourColor.LocalPortTripleExit

/-!
# The two middle exits opposite three consecutive fives

Erase the hub and the three fives. The eight remaining sites are the
four seams and the four other spokes in reverse order. Inserting a hub
colour recovers the seven-site word for the path. To count openings at
one of the two opposite spokes we have to insert its actual colour and
keep a compatible assignment on the entire path.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Opposite
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

abbrev Rim := Word 8

abbrev inner (w : Rim) (h : Ink) : Triple.Rim :=
  ![h, w 7, w 0, w 1, w 2, w 3, w 4]

abbrev fits (w : Rim) (h a b c : Ink) :=
  Triple.path (inner w h) a b c ∧ Triple.free (inner w h) a b c h

abbrev fill (w : Rim) :=
  ∃ h, h ≠ w 5 ∧ h ≠ w 6 ∧ h ≠ w 4 ∧ h ≠ w 7 ∧ Triple.fill (inner w h)

def pay (w : Rim) (j : Fin 8) : ℤ :=
  Triple.sumPath (inner w (w j)) fun a b c =>
    if Triple.free (inner w (w j)) a b c (w j) then 1 else 0

theorem pay_eq (w : Rim) (j : Fin 8) :
    pay w j = ∑ a, ∑ b, ∑ c, if fits w (w j) a b c then (1:ℤ) else 0 := by
  rw [pay,Triple.sumPath_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [← ite_and]

theorem pay_fix (w : Rim) (j : Fin 8) (x y : Ink) :
    pay (fix x y ∘ w) j = pay w j := by
  let e := Equiv.ofBijective (fix x y) ⟨fix_inj _ _,fix_surj _ _⟩
  rw [pay_eq,pay_eq]
  symm
  refine Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b =>
    Fintype.sum_equiv e _ _ fun c => ?_
  have g : inner (fix x y ∘ w) ((fix x y ∘ w) j) = fix x y ∘ inner w (w j) := by
    funext l
    fin_cases l <;> rfl
  simp only [fits,g]
  simp only [e,Equiv.ofBijective_apply,Triple.path,Triple.left,Triple.middle,Triple.right,
    Triple.free,
    Function.comp_apply,ne_eq,(fix_inj x y).eq_iff]

abbrev change (w : Rim) (a : Ink) (i j : Fin 8) (b : F2) (t : Fin 8) :=
  if ¬ between i j t ∧ bit a (w t) = b then w t + a else w t

abbrev wins (w : Rim) (a : Ink) (i : Fin 8) :=
  a ≠ 0 ∧ Turn w a i ∧ ∀ j, Turn w a j → bit a (w i) ≠ bit a (w j) →
    fill (change w a i j 0) ∨ fill (change w a i j 1)

abbrev escape (w : Rim) := ∃ a i, wins w a i

theorem changes (w : Rim) (a : Ink) (i j : Fin 8) (b : F2) :
    Fits w (change w a i j b) a i j i j := by
  constructor
  · intro x
    unfold change
    split <;> simp
  intro x y ne eq bits same
  exfalso
  have act : ¬ between i j x ∧ bit a (w x) = b := by
    by_contra no
    apply ne
    exact ite_eq_right no
  have act' : ¬ between i j y ∧ bit a (w y) = b :=
    ⟨fun h => act.1 (same.mpr h),bits.symm.trans act.2⟩
  apply ne
  rw [change,ite_eq_left act]
  rw [change,ite_eq_left act'] at eq
  have h : a = 0 := add_left_cancel (eq.trans (add_zero _).symm)
  rw [h,add_zero]

theorem escape_route {w : Rim} (h : escape w) : DiskReaches fill w := by
  obtain ⟨a,i,nz,t,plan⟩ := h
  intro W _ H z ring p ok eq
  subst w
  obtain ⟨j,ne,y,m⟩ := ring.divides p a i t
  have go (b : F2) := realize ok nz m m (changes _ _ _ _ b)
  rcases plan j y (ring.direction ⟨ne.symm,m⟩) with f|f
  · obtain ⟨q,r,g⟩ := go 0
    exact ⟨q,r,g.symm ▸ f⟩
  obtain ⟨q,r,g⟩ := go 1
  exact ⟨q,r,g.symm ▸ f⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Opposite
