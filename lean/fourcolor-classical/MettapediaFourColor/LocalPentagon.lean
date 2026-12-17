import MettapediaFourColor.LocalPivot

/-!
# A legal matching missing only one pair

In a spherical cubic graph of girth at least five, a one-zero flow on
a facial pentagon gives a Tait colouring or a state with at most two
free vertices. The second alternative does not assert that the last
pair can be matched.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R : V → V → V} {i j k l m : V} {a : Ink} {f : Sym2 V → Ink}

theorem Rim.last_tip (g : Geometry G) (r : Rho G R) (nt : ¬TaitColorable G)
    (h : Locked G R) (p : Rim G R i j k l m) (s : EqualArms G l m f a) :
    tip R f (R k l) k = f s(j,k) := by
  have d := p.read g r s
  obtain ⟨w,t,eq,_⟩ := d.advance g r nt h p s
  have ku := r.near p.kl
  have uj := (r.corner g p.jk.symm p.rk).1
  have ik := p.ik r
  have b : w s(i,R i j) = f s(j,k) := by
    refine (retained_ink t.toSingle eq (r.near p.ij) ?_).mpr (.inr d.first)
    exact fun z => (Sym2.eq_iff.mp z).elim (fun k => p.ij.ne k.1) (fun k => ik k.1)
  have tipb := h t p.ij.symm ik ku uj
  have track := r.near ku.symm
  have ne : R k l ≠ k := ku.ne.symm
  have z : s(R k l, R (R k l) k) ≠ s(j,k) := fun z =>
    (Sym2.eq_iff.mp z).elim (fun e => uj e.1) (fun e => ne e.1)
  have ink := (retained_ink t.toSingle eq track z).mp (tipb.symm.trans b)
  have ul := (r.away p.kl)
  have um : R k l ≠ m := fun e => g.triangle p.kl p.lm (e ▸ ku.symm)
  exact ink.resolve_left (s.nonzero (not_or.mpr ⟨ul,um⟩) track)

/-- Reading the same argument in the other direction determines the
tip at the opposite spoke. -/
theorem Rim.first_tip (g : Geometry G) (r : Rho G R) (nt : ¬TaitColorable G)
    (h : Locked G R) (p : Rim G R i j k l m) (s : EqualArms G l m f a) :
    tip R f (R i j) i = a := by
  have z := (p.mirror g r).last_tip g (r.reverse g) nt (h.mirror g r) s.rev
  have b : back R i m = R i j := by rw [back,p.ri]
  have u := (p.read g r s).first
  rw [b,tip_sum g r (r.near p.ij).symm (show Boundary G f 0 from s.sum),
      Sym2.eq_swap (a := R i j),u,Sym2.eq_swap (a := j) (b := i)] at z
  have middle := (p.read g r s).middle
  rw [p.step.spoke g r (show Boundary G f 0 from s.sum),
    Sym2.eq_swap (a := j) (b := i),← z,add_comm,← add_assoc,ink_twice,zero_add] at middle
  exact middle

theorem Rim.unlock (g : Geometry G) (r : Rho G R) (nt : ¬TaitColorable G)
    (p : Rim G R i j k l m) (s : EqualArms G l m f a) : ¬ Locked G R := by
  intro h
  obtain ⟨w,t,_,keep⟩ := (p.read g r s).advance g r nt h p s
  have old := p.first_tip g r nt h s
  have new := p.step.step.step.last_tip g r nt h t
  rw [keep,old] at new
  have eq : w s(i,j) = w s(i,m) := by
    rw [Sym2.eq_swap (a := i) (b := j),Sym2.eq_swap (a := i) (b := m),
        t.left _ p.ij.symm (p.ik r),new]
  exact (p.step.step.step.step.ik r).symm (t.distinct g
    (not_or.mpr ⟨p.ij.ne,p.ik r⟩) p.ij p.mi.symm eq)

/-- The only global geometric input is the integration of a conserved
field into face potentials of the supplied spherical rotation. -/
theorem one_pair [DecidableEq V] (g : Geometry G) (D : Data G)
    (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
    (p : Rim G (around D) i j k l m) (s : Single G l m f)
    (nt : ¬TaitColorable G) : Spare G := by
  by_contra no
  obtain ⟨w,a,t⟩ := s.equalize g nt
  have r := around_rho D sphere g
  apply p.unlock g r nt t
  intro x y k a z u v e n d m
  obtain ⟨_,side⟩ := sides_of_single D sphere g z.toSingle
  exact z.align g r side no e n d m

end
end FourColor.Augment.Local
