import MettapediaFourColor.LocalBalance

/-! # Transporting the missing edge between two fixed components -/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} {G H : SimpleGraph V} {x y u v i j z : V}
  {a b : Ink} {f k l : Sym2 V → Ink}

theorem Thread.chain (s : Thread G H x y a k) (t : Thread G H y z a l)
    (h : H.Reachable x y) : Thread G H x z a (k+l) := by
  refine ⟨s.ends.next t.ends,fun i j => ?_⟩
  simp only [Pi.add_apply]
  rcases s.support i j with u|⟨u,m,r⟩ <;> rcases t.support i j with v|⟨v,e,w⟩
  · exact .inl (by rw [u,v,zero_add])
  · exact .inr ⟨by rw [u,v,zero_add],e,h.trans w⟩
  · exact .inr ⟨by rw [u,v,add_zero],m,r⟩
  exact .inl (by rw [u,v,ink_twice])

theorem retained_ink (s : Single G x y f) (eq : tracks G f a = tracks G k a)
    (h : G.Adj i j) (off : s(i, j) ≠ s(x, y)) :
    f s(i,j) = a ↔ k s(i,j) = 0 ∨ k s(i,j) = a := by
  have t := congrArg (fun H : SimpleGraph V => H.Adj i j) eq
  change (tracks G f a).Adj i j = (tracks G k a).Adj i j at t
  rw [on_track h,on_track h] at t
  have z : f s(i,j) ≠ 0 := mt (s.zero i j h).mp off
  have l := Iff.of_eq t
  tauto

variable [Fintype V] [DecidableRel G.Adj]

theorem EqualArms.pass (g : Geometry G) (nt : ¬TaitColorable G) (s : EqualArms G x y f b)
    (az : a ≠ 0) (ab : a ≠ b) (e : G.Adj u v) (c : f s(u, v) = a)
    (path : (tracks G f a).Reachable x u) (t : Thread G (tracks G f a) y v a l) :
    ∃ k d, EqualArms G u v k d ∧ tracks G k a = tracks G f a ∧
      ∀ i, ¬(tracks G f a).Reachable x i → ∀ j, (tracks G f a).Adj i j →
        l s(i,j) = 0 → k s(i,j) = f s(i,j) := by
  obtain ⟨r,h⟩ := thread_of_reachable g (H := tracks G f a) (fun _ _ h => h.1) a path.symm
  obtain ⟨w,eq⟩ := s.move g az e c h t
  let f' := shift x y u v a f r l
  have missing : ∀ i, i = x ∨ i = y → ∀ j, G.Adj i j → f s(i,j) ≠ a := by
    rintro i (rfl|rfl) j ij z
    · by_cases d : j = y
      · exact az (z.symm.trans ((s.zero _ _ ij).mpr (by rw [d])))
      exact ab (z.symm.trans (s.left _ ij d))
    by_cases d : j = x
    · exact az (z.symm.trans ((s.toSingle.swap.zero _ _ ij).mpr (by rw [d])))
    exact ab (z.symm.trans (s.right _ ij d))
  have p := s.full g az missing
  have absent : ∀ i, i = u ∨ i = v → ∀ j, G.Adj i j → f' s(i,j) ≠ a := by
    intro i d j ij z
    have ne : s(i,j) ≠ s(u,v) := fun b => az (z.symm.trans ((w.zero _ _ ij).mpr b))
    have m : (inkPair G f a).Adj i j := ⟨ij,(retained_ink w eq ij ne).mp z⟩
    have n : (inkPair G f a).Adj u v := ⟨e,.inr c⟩
    rcases d with rfl|rfl
    · exact ne (by rw [p.unique m n])
    exact ne (by rw [p.unique m n.symm,Sym2.eq_swap])
  obtain ⟨j,_,d,_,n,_,_⟩ := arms g e.symm
  obtain ⟨k,s',z,off⟩ := w.balance g nt az absent d n.symm rfl
  rw [eq] at off z
  refine ⟨_,_,s',z,?_⟩
  intro i no j ij clear
  have out : ¬(tracks G f a).Reachable u i := fun p => no (path.trans p)
  obtain ⟨l1,l2⟩ := (on_track ij.1).mp ij
  have ex : s(i, j) ≠ s(x, y) := mt (s.zero i j ij.1).mpr l1
  have ev : s(i,j) ≠ s(v,u) := fun q => l2 (by rw [q,Sym2.eq_swap,c])
  rw [off i out j ij.1]
  simp only [shift,Pi.add_apply,pulse,ite_eq_right ex,ite_eq_right ev,clear,h.off out,add_zero]

end
end FourColor.Augment.Local
