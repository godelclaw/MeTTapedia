import MettapediaFourColor.LocalPortNormalize

/-!
# Moving a four-port opening along a pentagon

Write the rim from the gap as 0 A C B A. Exchange A and C on the
path through the last A. If the two arms do not split, the new row is
0 A C B C. Add B on the rim to obtain B C A 0 A. The new gap has
four equal arms again. The matching made of the zero edge and the
B-edges has not changed anywhere.
-/
namespace FourColor.Augment.Local.Port
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : V → V → V}
  {i j k l m x y r : V} {a b : Ink} {f h : Sym2 V → Ink}

theorem Change.fixed (c : Change G x y f h b r) (o : Opened G x y f) :
    inkPair G h b = inkPair G f b := by
  have side (i j) (hi : Interior x y i) (e : G.Adj i j) :
      h s(i,j) = 0 ∨ h s(i,j) = b ↔ f s(i,j) = 0 ∨ f s(i,j) = b := by
    rw [c.read i hi j e]
    split
    · exact (show ∀ a z : Ink, exchangeInk a z = 0 ∨ exchangeInk a z = a ↔
        z = 0 ∨ z = a by decide +kernel) _ _
    rfl
  ext i j
  change G.Adj i j ∧ _ ↔ G.Adj i j ∧ _
  refine and_congr_right fun e => ?_
  by_cases z : s(i,j) = s(x,y)
  · simp [z,c.gap,(o.zero _ _ o.edge).mpr rfl]
  rcases one_end e z with d|d
  · exact side i j d e
  rw [Sym2.eq_swap (a := i)]
  exact side j i d e.symm

def rerim (i j k l m : V) (b : Ink) (h : Sym2 V → Ink) :=
  shift l m k j b h (pulse k l b) (pulse m i b + pulse i j b)

theorem rerim_off {e : Sym2 V} (ij : e ≠ s(i, j)) (jk : e ≠ s(j, k))
    (kl : e ≠ s(k, l)) (lm : e ≠ s(l, m)) (mi : e ≠ s(m, i)) :
    rerim i j k l m b h e = h e := by
  simp [rerim,shift,pulse,ij,jk,kl,lm,mi]

variable [Fintype V] [DecidableRel G.Adj]

theorem pivot_of_return (g : Geometry G) (rho : Rho G R) (p : Rim G R i j k l m)
    (s : EqualArms G l m f a) (c : Change G l m f h (f s(j, k)) k)
    (ok : Single G l m h) :
    EqualArms G k j (rerim i j k l m (f s(j,k)) h) a ∧
    inkPair G (rerim i j k l m (f s(j,k)) h) (f s(j,k)) = inkPair G f (f s(j,k)) := by
  let b := f s(j,k)
  have read := p.read g rho s
  have act : a ≠ b := read.ne.symm
  have km := p.step.step.ik rho
  have li := p.step.step.step.ik rho
  have jl := p.step.ik rho
  have ik := p.ik rho
  have larm := s.left _ p.kl.symm km
  have marm := s.right _ p.mi li.symm
  have lk : h s(l,k) = a + b := by
    rw [c.arm p.kl.symm km.symm,ite_eq_left (.refl _),larm,
      exchangeInk,ite_eq_right (not_or.mpr ⟨s.live,act⟩)]
  obtain ⟨v,vm,vk,all⟩ := last_neighbor g p.lm p.kl.symm km.symm
  have lv := (all v).mpr (.inr (.inl rfl))
  have back : (strand G l m f b).Reachable k v := by
    by_contra no
    have d := ok.same g p.kl.symm km lv vm
    rw [lk,c.arm lv vm.symm,ite_eq_right no,s.left _ lv vm] at d
    exact read.nonzero (add_left_cancel (d.trans (add_zero _).symm))
  have right := (c.pair g s.toSingle p.kl.symm lv km.symm vm.symm vk.symm
    (larm.trans_ne act) back).2 i p.mi li.symm
  have off : ¬(strand G l m f b).Reachable k i := by
    intro w
    rw [c.right p.mi li,ite_eq_left w,marm,exchangeInk,
      ite_eq_right (not_or.mpr ⟨s.live,act⟩)] at right
    exact read.nonzero (add_left_cancel (right.trans (add_zero _).symm))
  have unchanged : h s(i,j) = f s(i,j) := by
    rw [c.read i ⟨li.symm,p.mi.ne.symm⟩ j p.ij,ite_eq_right off]
  have keep := c.fixed (entry s.toSingle)
  have same : tracks G h b = tracks G f b := by unfold tracks b; rw [keep]
  have active : h s(k,j) = b := by
    rw [Sym2.eq_swap (a := k),c.read j ⟨jl,(p.step.step.step.step.ik rho).symm⟩ k p.jk]
    simp [exchangeInk,b]
  have sub : tracks G f b ≤ G := fun _ _ e => e.1
  have one := one_thread g sub read.low.symm b
  have two := (one_thread g sub read.hi b).chain (one_thread g sub read.mid b) read.hi.reachable
  rw [← same] at one two
  obtain ⟨new,track⟩ := ok.move g read.nonzero p.jk.symm active one two
  let q := rerim i j k l m b h
  have kl : q s(k,l) = a := by
    rw [Sym2.eq_swap (a := l)] at lk
    simp only [q,rerim,shift,Pi.add_apply,pulse,Sym2.eq_iff,lk]
    simp [p.kl.ne,p.jk.ne.symm,km,ik.symm,jl.symm,add_assoc]
  have ji : q s(j,i) = a := by
    have mid : f s(i,j) + b = a := by
      have u := read.middle
      rw [p.step.spoke g rho (show Boundary G f 0 from s.sum),Sym2.eq_swap (a := j)] at u
      exact u
    rw [Sym2.eq_swap (a := j)]
    simp only [q,rerim,shift,Pi.add_apply,pulse,Sym2.eq_iff,unchanged]
    simp [p.ij.ne,li.symm,p.mi.ne.symm,ik,p.jk.ne,jl,(p.step.step.step.step.ik rho).symm,mid]
  refine ⟨⟨new,s.live,fun _ e n => (new.same g e n p.kl jl.symm).trans kl,
    fun _ e n => (new.swap.same g e n p.ij.symm ik).trans ji⟩,?_⟩
  exact tracks_unique (fun _ _ e => e.1) (fun _ _ e => e.1) (track.trans same)

/-- Geometry fixes both the direction and the starting vertex.
A single switch either permits completion or moves the gap to the
next pair of equal arms, with one full perfect matching retained. -/
theorem pivot (g : Geometry G) (rho : Rho G R) (p : Rim G R i j k l m)
    (s : EqualArms G l m f a) :
    let b := f s(j,k)
    let t := turn G l m f b k
    let q := rerim i j k l m b t
    Change G l m f t b k ∧
      (¬ Single G l m t ∨
       EqualArms G j k q a ∧ inkPair G q b = inkPair G f b ∧
        ∃ H K, Partner G (inkPair G f b) H l m ∧ Partner G (inkPair G f b) K j k) := by
  intro b t q
  have d := p.read g rho s
  have c := turn_change (entry s.toSingle) d.nonzero
    (show Interior l m k from ⟨p.kl.ne,p.step.step.ik rho⟩)
  refine ⟨c,or_iff_not_imp_left.mpr fun w => ?_⟩
  obtain ⟨u,v⟩ := pivot_of_return g rho p s c (not_not.mp w)
  obtain ⟨z,za,zb,live⟩ := (show ∀ a b : Ink, ∃ z : Ink, z ≠ a ∧ b ≠ z ∧ z ≠ 0
    by decide +kernel) a b
  refine ⟨u.rev,v,inkPair G f z,inkPair G q z,
    s.partner g d.nonzero d.ne live za zb,?_⟩
  rw [← show inkPair G q b = inkPair G f b from v]
  exact u.rev.partner g d.nonzero d.ne live za zb

end
end FourColor.Augment.Local.Port
