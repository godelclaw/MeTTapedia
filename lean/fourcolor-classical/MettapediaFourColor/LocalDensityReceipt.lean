import MettapediaFourColor.LocalDensitySend

/-! # The receiver has room for every incoming unit -/
namespace FourColor.Augment.Local.Density
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {p q : V → F2} {x y z v w r s t : V}
variable [Fintype V] [DecidableRel G.Adj]

theorem Fork.pin (g : Geometry G) (u : Peak G p)
    (h : Fork G p x y z v) (k : Arm G p z w)
    (a : G.Adj x r) (b : r ≠ y) (c : r ≠ z)
    (l : G.Adj r s) (e : Arm G p s t) :
    ∃ j, (req G p).Adj t j ∧ G.Adj j x ∧ twicePaid G p j := by
  obtain ⟨j,m⟩ := e.right
  by_cases jy : j = y
  · exact ⟨_,jy ▸ m,h.l.symm,_,h.arm⟩
  by_cases jz : j = z
  · exact ⟨_,jz ▸ m,h.r.symm,_,k⟩
  have sig := eq2 (off a h.free) (off l (h.third g u a b c))
  have sx : s ≠ x := fun q => clear.mp h.free (q ▸ e.left)
  have tx : t ≠ x := fun q => clear.mp h.free (q ▸ e.right)
  have tv : t ≠ v := fun q => e.apart (sig.symm.trans (h.end_sign.trans
    (congrArg p q.symm)))
  have ty : t ≠ y := fun q => b (g.square a l (q ▸ e.edge) h.l.symm sx.symm)
  have tz : t ≠ z := fun q => c (g.square a l (q ▸ e.edge) h.r.symm sx.symm)
  have jx : j ≠ x := fun q => h.free _ (q ▸ m.symm)
  have jv : j ≠ v := fun q => e.apart (sig.symm.trans (h.end_sign.trans
    ((congrArg p q.symm).trans m.2.symm)))
  have tm : (req G (fan p x y z v)).Adj t j :=
    (remote tv jv).mpr ((remote tz jz).mpr ((remote ty jy).mpr ((remote tx jx).mpr m)))
  have rx := h.third_edge g a b c
  obtain ⟨i,d⟩ := h.keeps g u k a b c l e.left
  have rt : r ≠ t := fun q => clear.mp (h.third g u a b c) (q.symm ▸ e.right)
  have st := (h.peak g u).stable g
  have ri : r ≠ i := fun q => sx (st.unique (q.symm ▸ d.symm) rx)
  have ti : t ≠ i := fun q => e.apart
    (show p s = p t from by
      have sj := st.unique (q.symm ▸ d.symm) tm
      rw [sj,m.2])
  exact ((h.peak g u).no_three g d l.symm e.edge rt ri ti rx tm).elim

theorem bad.room (g : Geometry G) (u : Peak G p) (e : bad G p x)
    (a : G.Adj x r) (f : Free (req G p) r)
    (l : G.Adj r s) (i : busy G p s) (m : G.Adj r t) (j : busy G p t) : s = t := by
  obtain ⟨y,z,v,w,h,k⟩ := e
  have b : r ≠ y := fun n => clear.mp f (n.symm ▸ h.arm.left)
  have c : r ≠ z := fun n => clear.mp f (n.symm ▸ k.left)
  obtain ⟨_,p₁⟩ := h.keeps g u k a b c l i
  obtain ⟨_,p₂⟩ := h.keeps g u k a b c m j
  exact Classical.byContradiction fun ne =>
    (h.peak g u).no_three g (h.third_edge g a b c) l m ne
      (fun q => clear.mp h.free (q ▸ i)) (fun q => clear.mp h.free (q ▸ j)) p₁ p₂

theorem bad.unique (g : Geometry G) (u : Peak G p) (e : bad G p x)
    (a : G.Adj x r) (f : Free (req G p) r) (l : G.Adj r s)
    (i : twicePaid G p s) (d : bad G p w) (m : G.Adj w r) : x = w := by
  obtain ⟨t,t'⟩ := i
  have pin (z : V) (b : bad G p z) (n : G.Adj z r) :
      ∃ j, (req G p).Adj t j ∧ G.Adj j z ∧ twicePaid G p j ∧ Free (req G p) z := by
    obtain ⟨y,z',v,w,h,k⟩ := b
    obtain ⟨j,hj,hz,d⟩ := h.pin g u k n
      (fun q => clear.mp f (q.symm ▸ h.arm.left))
      (fun q => clear.mp f (q.symm ▸ k.left)) l t'
    exact ⟨j,hj,hz,d,h.free⟩
  obtain ⟨j,rj,lx,⟨_,d'⟩,fx⟩ := pin _ e a
  obtain ⟨k,rk,lw,_,fw⟩ := pin _ d m
  exact d'.exit g lx fx (((u.stable g).unique rj rk).symm ▸ lw) fw

end
end FourColor.Augment.Local.Density
