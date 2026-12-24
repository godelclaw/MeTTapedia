import MettapediaFourColor.LocalPortRegionEar

/-!
# A small side supplies the outer fork

Walk along the two spokes at i and m. The outer vertices a and b
lie on the small side. The F-mate of a and the next free neighbour
of b must coincide. Otherwise the side contains six distinct vertices.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Wall
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
variable {S : V → Prop} {d : K.Dart} {m : V} {R : V → V → V}

include g in
theorem meet {a b : V} (t : Partner K F H i j)
    (h : Isolated K H i j S) (small : (side S).card ≤ 5)
    (mi : K.Adj m i) (ia : K.Adj i a) (am : a ≠ m) (aj : a ≠ j)
    (mb : (K \ H).Adj m b) (bi : b ≠ i) (sm : S m) :
    ∃ x, F.Adj a x ∧ (K \ H).Adj b x := by
  have sa := h.closed h.inside (t.symm.off_arm ia aj)
  have sb := h.closed sm mb
  have ab : a ≠ b := fun e => g.triangle mi ia (e.symm ▸ mb.1.symm)
  obtain ⟨x,ax⟩ := t.first.hit a
  have free := t.off_other ax ia.ne.symm aj
  have sx := h.closed sa free
  have xi : x ≠ i := fun e => aj (t.first.unique (e ▸ ax.symm) t.mark.1)
  have xm : x ≠ m := fun e => g.triangle mi ia (e ▸ free.1)
  have xb : x ≠ b := fun e => bi (g.square mi ia (e ▸ free.1) mb.1.symm am.symm).symm
  obtain ⟨z,bz⟩ := t.second.hit b
  obtain ⟨v,vm,vz,row⟩ := last_neighbor g mb.1.symm (t.second.sub bz)
    (fun e => mb.2 (e.symm ▸ bz.symm))
  have bv : (K \ H).Adj b v :=
    ⟨(row _).mpr (.inr (.inl rfl)),fun e => vz (t.second.unique e bz)⟩
  have sv := h.closed sb bv
  have vi : v ≠ i := fun e => g.triangle mb.1 (e ▸ bv.1) mi.symm
  have va : v ≠ a := fun e => bi (g.square mi ia (e ▸ bv.1.symm) mb.1.symm am.symm).symm
  refine ⟨x,ax,?_⟩
  by_cases vx : v = x
  · exact vx ▸ bv
  have sub : ({v,x,b,a,m,i} : Finset V) ⊆ side S := by
    intro w e
    simp only [Finset.mem_insert,Finset.mem_singleton] at e
    apply mem_side.mpr
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl
    · exact sv
    · exact sx
    · exact sb
    · exact sa
    · exact sm
    · exact h.inside
  have n := Finset.card_le_card sub
  simp [vx,bv.1.ne.symm,va,vm,vi,xb,free.1.ne.symm,xm,xi,ab.symm,
    mb.1.ne.symm,bi,am,ia.ne.symm,mi.ne] at n
  omega

include g in
theorem supplied (internal : CubicDualInternallySixConnected K) (large : 13 ≤ Fintype.card V)
    (r : Rho K R) (u : Local.Rim K R i j k l m)
    (t : Partner K F H i j) (apart : ¬ (K \ F).Reachable i j)
    (h : Isolated K H i j S) (small : (side S).card ≤ 5) :
    Site K F k l ∧ ∃ x, F.Adj (R i j) x ∧ (K \ H).Adj (R m i) x := by
  have mj := u.step.step.step.step.ik r
  have ki := (u.ik r).symm
  have sm := h.closed h.inside (t.symm.off_arm u.mi.symm mj)
  have nk : ¬ S k := h.rev.closed h.outside (t.rev.symm.off_arm u.jk ki)
  have nl : ¬ S l := fun sl => no_ear g internal large h.thin (h.five g internal small)
    h.inside h.outside nk sl u.ij u.jk u.kl (u.step.step.step.ik r).symm
  have ml := h.takes sm u.lm.symm nl
  have other := t.rev.two_steps g (fun z => apart z.symm)
    (t.rev.off_arm u.jk ki).reachable (t.off_arm u.mi.symm mj).reachable
    u.kl u.lm (u.step.step.ik r)
  have q : Site K F k l := other.resolve_right fun ⟨_,p⟩ =>
    (t.symm.off_other ml u.mi.ne mj).2 p.mark.1.symm
  have mb : (K \ H).Adj m (R m i) :=
    ⟨r.near u.mi,fun e => (r.corner g u.lm.symm u.rm).1 (t.second.unique e ml)⟩
  exact ⟨q,meet g t h small u.mi (r.near u.ij) (r.corner g u.mi.symm u.ri).1
    (r.away u.ij) mb (r.away u.mi) sm⟩

end Wall

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
