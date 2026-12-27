import MettapediaFourColor.StraightDisk

/-!
# Whole-component operations with an arbitrary naming of the four colours
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Window
variable {s : Window H}

abbrev Names := Fin 4 ↪ Ink

structure Row (s : Window H) (p : V → Ink) (c : Names) (i j b k v z w : Fin 4) : Prop where
  left : p s.u = c i
  front : p s.j = c j
  back : p s.b = c b
  next : p s.k = c k
  right : p s.v = c v
  base : p s.z = c z
  top : p s.w = c w

theorem name_row (ok : Vertex.Proper H p) (e : s.Paired p) (a : s.Aligned p) :
    ∃ c : Names, s.Row p c 0 2 1 2 0 1 2 := by
  obtain ⟨t,tu,tz,tw⟩ := (show ∀ x y z : Ink, ∃ t : Ink, t ≠ x ∧ t ≠ y ∧ t ≠ z
    by decide +kernel) (p s.u) (p s.z) (p s.w)
  have uz : p s.u ≠ p s.z := e.1.symm ▸ ok s.vz
  have wu := ok s.wu
  have zw := ok s.zw
  have inj : Function.Injective ![p s.u,p s.z,p s.w,t] := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [tu,tu.symm,tz,tz.symm,tw,tw.symm,uz,uz.symm,wu,wu.symm,zw,zw.symm]
  exact ⟨⟨_,inj⟩,rfl,a.2,a.1,e.2.symm.trans a.2,e.1.symm,rfl,rfl⟩

namespace Names
variable {c : Names} {i j k : Fin 4} {x y : V}

theorem diff (c : Names) (h : i ≠ j) : c i ≠ c j := c.injective.ne h

theorem nz (c : Names) (h : i ≠ j) : c i + c j ≠ 0 := (ink_zero _ _).not.mpr (diff c h)

theorem vertex (hx : p x = c i) (j : Fin 4) :
    Vertex.flip H p (c i + c j) x x = c j := by
  simp [Vertex.flip,hx,←add_assoc]

theorem off (hx : p x = c i) (hy : p y = c k) (ki : k ≠ i) (kj : k ≠ j) :
    Vertex.flip H p (c i + c j) x y = c k := by
  have no : ¬(Vertex.chains H p (c i + c j)).Reachable x y :=
    separated (by rw [hx,hy]; exact diff c ki.symm)
      (by rw [hx,hy]; exact fun h => diff c kj (add_left_cancel h.symm))
  simp [Vertex.flip,no,hy]

theorem avoid (hx : p x = c i) (ki : k ≠ i) (kj : k ≠ j) (ne : c k ≠ p y) :
    c k ≠ Vertex.flip H p (c i + c j) x y := by
  unfold Vertex.flip
  split
  next h =>
    rcases Vertex.two_colours h with h|h
    · rw [h,hx,←add_assoc,ink_twice,zero_add]; exact diff c kj
    rw [h,add_assoc,ink_twice,add_zero,hx]
    exact diff c ki
  exact ne

theorem match_diff (c : Names) :
    c 0 + c 1 = c 2 + c 3 ∧ c 0 + c 2 = c 1 + c 3 := by
  exact (show ∀ x y z t : Ink,
    x ≠ y → x ≠ z → x ≠ t → y ≠ z → y ≠ t → z ≠ t →
    x+y=z+t ∧ x+z=y+t by decide +kernel) _ _ _ _
    (diff c (by decide)) (diff c (by decide)) (diff c (by decide))
    (diff c (by decide)) (diff c (by decide)) (diff c (by decide))

end Names

variable {c : Names}

theorem separated_switch (disk : s.Disk) (ok : Vertex.Proper H p)
    (i j k l : Fin 7) (ord : Dual.PlanarCuts.Ordered i j k l)
    (path : (Vertex.chains H p d).Reachable (s.rim i) (s.rim k))
    {a b e : Fin 4} (ix : p (s.rim i) = c a) (jx : p (s.rim j) = c b)
    (pair : d = c b + c e) (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e) :
    ¬ (Vertex.chains H p d).Reachable (s.rim j) (s.rim l) := by
  refine stop disk ok (pair.symm ▸ Names.nz c be) i j k l ord path ?_ ?_
  · rw [ix,jx]
    exact Names.diff c ab
  rw [ix,jx,pair,add_comm (c b)]
  exact fun h => Names.diff c ae (add_right_cancel h.symm)

end Window

end
end FourColor.Augment.Local.Straight
