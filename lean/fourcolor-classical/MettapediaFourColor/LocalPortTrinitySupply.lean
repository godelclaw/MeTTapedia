import MettapediaFourColor.LocalPortTrinityContact

/-!
# Recognizing two interacting triangles without a supplied disk
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Trinity
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h t : V} {b : Fin 7 → V}

variable [G.LocallyFinite] {a c i j k l w : V}

/-- Across an edge on a hexagon, the other three vertices form a face of fives. -/
structure Cap (G : SimpleGraph V) [G.LocallyFinite] (h x y z : V) : Prop where
  hub : G.degree h = 6
  left : G.degree x = 5
  right : G.degree y = 5
  tip : G.degree z = 5
  far : h ≠ z
  hx : G.Adj h x
  hy : G.Adj h y
  xy : G.Adj x y
  xz : G.Adj x z
  yz : G.Adj y z

theorem Cap.flip (p : Cap G h x y t) : Cap G h y x t :=
  ⟨p.hub,p.right,p.left,p.tip,p.far,p.hy,p.hx,p.xy.symm,p.yz,p.xz⟩

/-- Only adjacencies, non-adjacencies and degrees are tested. -/
structure Contact (G : SimpleGraph V) [G.LocallyFinite] (h j w x z u v t : V) : Prop where
  left : Cap G h x w z
  right : Cap G j u v t
  common : G.Adj h j
  join : G.Adj j w
  hu : ¬ G.Adj h u
  hv : ¬ G.Adj h v
  wu : ¬ G.Adj w u
  wv : ¬ G.Adj w v

variable [Finite V] (geo : WheelGeometricDomain.Data R)
include geo

theorem Cap.chart (p : Cap G h x y t) (order : Corner R h y x) :
    ∃ b, Triangle.Rows R x y h b ∧ b 2 = t := by
  obtain ⟨r,o,r0,r1⟩ := RimAt.start geo p.hub order
  obtain ⟨b,f,-⟩ := Triangle.glue geo o (r0.symm ▸ p.left) (r1.symm ▸ p.right)
  rw [r0,r1] at f
  refine ⟨b,f,?_⟩
  have third : Corner R x y t := by
    rcases geo.triangle_facial _ _ _ p.xy p.yz p.xz.symm with c|c
    · exact c
    exact (p.far (corner_left_unique (f.a.order 0) c)).elim
  exact corner_left_unique (Corner.rotate _ geo.triangular (f.a.order 4))
    (Corner.rotate _ geo.triangular third)

theorem Cap.layout (p : Cap G h x y t) :
    ∃ a c b, Triangle.Rows R a c h b ∧ b 2 = t ∧ (a = x ∧ c = y ∨ a = y ∧ c = x) := by
  rcases geo.triangle_facial _ _ _ p.hx p.xy p.hy.symm with order|order
  · obtain ⟨b,f,e⟩ := p.flip.chart geo order
    exact ⟨y,x,b,f,e,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨b,f,e⟩ := p.chart geo order
  exact ⟨x,y,b,f,e,.inl ⟨rfl,rfl⟩⟩

omit [Finite V] in
theorem flank (f : Triangle.Rows R a c h b) (e : G.Adj h j) (q : G.Adj w j)
    (dj : G.degree j = 6) (sa : G.degree a = 5) (sc : G.degree c = 5)
    (u : w = a ∨ w = c) : j = b 4 ∨ j = b 0 := by
  have x : j ≠ a := by rintro rfl; omega
  have y : j ≠ c := by rintro rfl; omega
  obtain ⟨i,rfl⟩ := f.c.covers e
  have mid (v : Fin 6) (l : v = 3 ∨ v = 4) :
      ¬G.Adj w (Triangle.third a c b v) := by
    rcases u with rfl|rfl <;> rcases l with rfl|rfl
    exacts [f.c.no_chord geo 0 3 (by decide) (by decide),
      f.c.no_chord geo 0 4 (by decide) (by decide),
      f.c.no_chord geo 1 3 (by decide) (by decide),
      f.c.no_chord geo 1 4 (by decide) (by decide)]
  fin_cases i
  exacts [(x rfl).elim,(y rfl).elim,.inl rfl,(mid 3 (.inl rfl) q).elim,
    (mid 4 (.inr rfl) q).elim,.inr rfl]

omit [Finite V] in
theorem back (f : Triangle.Rows R a c j b) (x : G.Adj j k) (u : ¬G.Adj k a) (v : ¬G.Adj k c) :
    k = b 5 ∨ k = b 6 := by
  obtain ⟨i,rfl⟩ := f.c.covers x
  have e := f.c.edge geo.triangular
  fin_cases i
  exacts [(v (e 0)).elim,(u (e 0).symm).elim,(v (e 1).symm).elim,.inl rfl,.inr rfl,
    (u (e 5)).elim]

abbrev centres (h j w x z u v t i : V) :=
  ((i = x ∨ i = w ∨ i = z) ∨ i = h) ∨ ((i = u ∨ i = v ∨ i = t) ∨ i = j)

theorem Contact.loop {z u v : V} (c : Contact G h j w x z u v t) :
    Compare R (centres h j w x z u v t) (Triple.dart c.left.hy) (Triple.dart c.left.hy) 6 4 := by
  obtain ⟨a,d,b,f,e,tag⟩ := c.left.layout geo
  obtain ⟨q,r,B,g,y,swap⟩ := c.right.layout geo
  have side : w = a ∨ w = d := tag.elim (fun t => .inr t.2.symm) (fun t => .inl t.1.symm)
  have da : G.degree a = 5 ∧ G.degree d = 5 := by
    rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exacts [⟨c.left.left,c.left.right⟩,⟨c.left.right,c.left.left⟩]
  have far (l : V) (m : G.Adj j l) (lu : ¬G.Adj l u) (lv : ¬G.Adj l v) :
      l = B 5 ∨ l = B 6 := by
    rcases swap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exacts [back geo g m lu lv,back geo g m lv lu]
  have outside : h = B 5 ∧ w = B 6 ∨ h = B 6 ∧ w = B 5 := by
    rcases far h c.common.symm c.hu c.hv with l|l <;>
      rcases far w c.join c.wu c.wv with r|r
    exacts [(c.left.hy.ne (l.trans r.symm)).elim,.inl ⟨l,r⟩,.inr ⟨l,r⟩,
      (c.left.hy.ne (l.trans r.symm)).elim]
  have jside := flank geo f c.common c.join.symm c.right.hub da.1 da.2 side
  refine contact f g (e.symm ▸ c.left.tip) (y.symm ▸ c.right.tip) ?_ ?_ c.left.right c.left.hy
    c.common c.join jside side outside
  · intro l
    simp only [patch,Triangle.inside,centres,e]
    intro mem
    left
    rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem
    rw [or_left_comm]
    exact mem
  intro l
  simp only [patch,Triangle.inside,centres,y]
  intro mem
  right
  rcases swap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem
  rw [or_left_comm]
  exact mem

end
end FourColor.Augment.Local.Port.Dual.Moment.Trinity
