import MettapediaFourColor.LocalPenta

/-!
# The spoke opposite a missing pentagon edge

If the far end of this spoke were on the component through l, the
gap could be moved to the spoke. Its two neighbours along the rim
would see the fixed colour on opposite sides, giving a repair.
Consequently the tip beyond i is protected when the gap moves to jk.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R : V → V → V} {i j k l m : V} {a b : Ink} {f : Sym2 V → Ink}

theorem Reading.protected (g : Geometry G) (r : Rho G R) (nt : ¬TaitColorable G)
    (h : Locked G R) (p : Rim G R i j k l m) (s : EqualArms G l m f a)
    (d : Reading G R i j k l m f a b) : ¬ (tracks G f b).Reachable l (R i j) := by
  intro path
  have iu := r.near p.ij
  have uj := r.away p.ij
  have um := (r.corner g p.mi.symm p.ri).1
  have sub : tracks G f b ≤ G := fun _ _ z => z.1
  obtain ⟨w,c,t,eq,_⟩ := s.pass g nt d.nonzero d.ne iu.symm
    (by rw [Sym2.eq_swap,d.first]) path (one_thread g sub d.hi b)
  have old : w s(m,l) = b := by
    refine (retained_ink t.toSingle eq p.lm.symm ?_).mpr
      (.inl ((s.toSingle.swap.zero _ _ p.lm.symm).mpr rfl))
    exact fun z => (Sym2.eq_iff.mp z).elim (fun k => um k.1.symm) (fun k => p.mi.ne k.1)
  have kept : w s(j,k) = b := by
    refine (retained_ink t.toSingle eq p.jk ?_).mpr (.inr d.pair)
    exact fun z => (Sym2.eq_iff.mp z).elim (fun k => uj k.1.symm) (fun k => p.ij.ne.symm k.1)
  have agree := h.agree g t.rev p.mi.symm um.symm p.ij uj.symm
  unfold tip at agree
  rw [p.rj,kept] at agree
  exact (r.corner g p.lm.symm p.rm).1 (t.distinct g
    (not_or.mpr ⟨um.symm,p.mi.ne⟩) (r.near p.mi) p.lm.symm (agree.trans old.symm))

theorem Reading.advance (g : Geometry G) (r : Rho G R) (nt : ¬TaitColorable G)
    (h : Locked G R) (p : Rim G R i j k l m) (s : EqualArms G l m f a)
    (d : Reading G R i j k l m f a b) :
    ∃ w, EqualArms G j k w a ∧ tracks G w b = tracks G f b ∧
      tip R w (R i j) i = tip R f (R i j) i := by
  have sub : tracks G f b ≤ G := fun _ _ z => z.1
  have path := (one_thread g sub d.hi b).chain (one_thread g sub d.mid b) d.hi.reachable
  obtain ⟨w,c,t,eq,still⟩ := s.pass g nt d.nonzero d.ne p.jk.symm
    (by rw [Sym2.eq_swap,d.pair]) d.low.reachable path
  have e := r.near p.jk
  have ji := (r.corner g p.ij.symm p.rj).1
  have jm := p.step.step.step.step.ik r
  have out : ¬ (tracks G f b).Reachable l j :=
    fun z => s.apart g nt d.nonzero (z.trans (d.hi.reachable.trans d.mid.reachable).symm)
  have arm : w s(j,R j k) = f s(j,R j k) := by
    apply still j out
    · exact (on_track e).mpr (by rw [d.middle]; exact ⟨s.live,d.ne.symm⟩)
    simp [pulse,jm.symm,p.ij.ne.symm,ji]
  rw [d.middle,t.right _ e (r.away p.jk)] at arm
  subst c
  refine ⟨_,t.rev,eq,?_⟩
  have iu := r.near p.ij
  have uj := r.away p.ij
  have um := (r.corner g p.mi.symm p.ri).1
  have ul : R i j ≠ l := fun z => g.triangle p.mi iu (z.symm ▸ p.lm)
  have track := r.near iu.symm
  apply still _ (d.protected g r nt h p s)
  · refine (on_track track).mpr ⟨s.nonzero (not_or.mpr ⟨ul,um⟩) track,fun z => ?_⟩
    exact r.away iu.symm (s.distinct g (not_or.mpr ⟨ul,um⟩) track iu.symm
      (z.trans (by rw [Sym2.eq_swap,d.first])))
  simp [pulse,um,iu.ne.symm,uj]

end
end FourColor.Augment.Local
