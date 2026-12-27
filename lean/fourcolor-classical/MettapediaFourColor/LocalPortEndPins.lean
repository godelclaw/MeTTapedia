import MettapediaFourColor.LocalPortEndExtend

/-!
# Three distinct large vertices in a failed extension

The middle step uses the actual length-two path in the low graph.
A single pin reused at consecutive vertices forces a triangle.
Reusing it across the length-two path forces a square.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : V → Prop} {x y z a b c : V} {t : V → Fin 3}

structure ShortFree (G : SimpleGraph V) : Prop where
  three : ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → G.Adj j k → False
  four : ∀ ⦃i j k w⦄, G.Adj i j → G.Adj j k → G.Adj k w → G.Adj w i →
    i ≠ k → j ≠ w → False

/-- Two length-three paths with a common central edge and all three pins distinct. -/
structure Triple (G : SimpleGraph V) (H : V → Prop) (a b c x y z : V) : Prop where
  first : H a
  second : H b
  third : H c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  offX : ¬ H x
  offY : ¬ H y
  offZ : ¬ H z
  ends : x ≠ z
  xy : G.Adj x y
  yz : G.Adj y z
  xa : G.Adj x a
  yb : G.Adj y b
  zc : G.Adj z c

theorem nearby (m : Crowded G (low H) (options G H t) x) : Next G H x := by
  by_contra no
  have two := m.2.1
  rw [option_size,ite_eq_right no] at two
  contradiction

omit [Fintype V] in
theorem read_equal (u : Next G H y) (eq : options G H t x = options G H t y) :
    t x = t y := by
  by_contra d
  have h : palette (t y) ∈ options G H t x := option_iff.mpr fun _ => Ne.symm d
  rw [eq] at h
  exact option_iff.mp h u rfl

theorem three_pins (short : ShortFree G) (p : Pins G H t)
    (run : Run G (low H) (options G H t)) :
    ∃ a b c x y z, Triple G H a b c x y z ∧ t a = t b ∧ t b = t c := by
  obtain ⟨i,j,k,u,v,eq,d,e,f,_,q⟩ := run
  obtain ⟨w,r⟩ := q.resolve_right fun h => short.three e h f
  have ij := read_equal (nearby v) eq
  have jk := read_equal (nearby w) r
  obtain ⟨a,ma,ia⟩ := nearby u
  obtain ⟨b,mb,jb⟩ := nearby v
  obtain ⟨c,mc,kc⟩ := nearby w
  have ni := mem_low.mp u.1
  have nj := mem_low.mp v.1
  have nk := mem_low.mp w.1
  refine ⟨a,b,c,i,j,k,⟨ma,mb,mc,?_,?_,?_,ni,nj,nk,d,e,f,ia,jb,kc⟩,?_,?_⟩
  · intro h
    exact short.three e ia (h.symm ▸ jb)
  · intro h
    exact short.four e f (h.symm ▸ kc) ia.symm d (fun m => nj (m.symm ▸ ma))
  · intro h
    exact short.three f jb (h.symm ▸ kc)
  · rw [← p.reads ni ma ia,← p.reads nj mb jb,ij]
  rw [← p.reads nj mb jb,← p.reads nk mc kc,jk]

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
