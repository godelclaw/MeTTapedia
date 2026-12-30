import MettapediaFourColor.LocalPortTrinitySupply

/-!
# A return from just one flank forces the opposite opening to close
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

variable [G.LocallyFinite] {S : V → Prop} {p : V → Ink}
  {j w u v : V} {c : Fin 7 → V}

open Triple (dart rate Lead Blocked)

variable {l : Fin 6 → V} {n m : ℕ} {P : (V → Ink) → Prop}

/-- At a 5,5 pair a comparison back to the pair need only be
non-strict. The excess at a flank equals half the opposite opening. -/
theorem cancelled [Fintype V] [DecidableEq V] (cuts : Disks R) (sevens : Opposite.Cuts R)
    (d : Blocked R S P) (r : RimAt R h l) (sh : S h)
    (sx : S (l 0)) (sy : S (l 1)) (dx : G.degree (l 0) = 5) (dy : G.degree (l 1) = 5)
    (i k : Fin 6) (side : i = 2 ∧ k = 4 ∨ i = 5 ∧ k = 3)
    (back : Compare R S (dart (r.spoke i)) (dart (r.spoke 0)) n m)
    (positive : 0 < n) (le : m ≤ n) : count P G h (l k) = 0 := by
  obtain ⟨left,right⟩ := d.both r sh sx sy dx dy
  have cmp : count P G h (l i) ≤ count P G h (l 0) :=
    le_of_mul_le_mul_left ((back.bound cuts sevens d).trans
      (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr le) nonneg)) (by omega)
  have := nonneg (P := P) (G := G) (u := h) (v := l k)
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem return_repair [Finite V] (atlas : Triple.Atlas R) (cuts : Disks R)
    (sevens : Opposite.Cuts R) (r : RimAt R h l) (sh : S h)
    (sx : S (l 0)) (sy : S (l 1)) (dx : G.degree (l 0) = 5) (dy : G.degree (l 1) = 5)
    (i k : Fin 6) (side : i = 2 ∧ k = 4 ∨ i = 5 ∧ k = 3)
    (back : Compare R S (dart (r.spoke i)) (dart (r.spoke 0)) n m)
    (positive : 0 < n) (le : m ≤ n) (start : Defect G h (l k) p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite V
  by_contra fail
  let P := Vertex.Route (erase G S) p
  have blocked : Blocked R S P := ⟨atlas,.orbit _ p,fun q r ok => fail ⟨q,r,ok⟩⟩
  have pos : 0 < count P G h (l k) := counted.mpr ⟨p,start,.refl⟩
  exact pos.ne' (cancelled cuts sevens blocked r sh sx sy dx dy i k side back positive le)

/-- One pentagonal triangle suffices. The two fives at h only need
to be adjacent. -/
structure Hook (G : SimpleGraph V) [G.LocallyFinite] (h j w x u v t : V) : Prop where
  hub : G.degree h = 6
  joint : G.degree w = 5
  other : G.degree x = 5
  hw : G.Adj h w
  hx : G.Adj h x
  wx : G.Adj w x
  right : Cap G j u v t
  common : G.Adj h j
  join : G.Adj j w
  hu : ¬ G.Adj h u
  hv : ¬ G.Adj h v
  wu : ¬ G.Adj w u
  wv : ¬ G.Adj w v

abbrev seven (h j w x u v t i : V) :=
  i = h ∨ i = j ∨ i = w ∨ i = x ∨ i = u ∨ i = v ∨ i = t

theorem Hook.along [Finite V] (geo : WheelGeometricDomain.Data R) (f : Hook G h j w x u v t) :
    Compare R (seven h j w x u v t) (dart f.common) (dart f.hw) 2 2 := by
  let E := seven h j w x u v t
  obtain ⟨q,r,B,g,y,swap⟩ := f.right.layout geo
  have free : ∀ i, patch q r j B i → E i := by
    rintro a ((e|e|e)|e)
    · right; right; right; right
      exact swap.elim (fun t => .inl (e.trans t.1)) (fun t => .inr (.inl (e.trans t.1)))
    · right; right; right; right
      exact swap.elim (fun t => .inr (.inl (e.trans t.2))) (fun t => .inl (e.trans t.2))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (e.trans y))))))
    exact .inr (.inl e)
  have far (l : V) (m : G.Adj j l) (lu : ¬G.Adj l u) (lv : ¬G.Adj l v) :
      l = B 5 ∨ l = B 6 := by
    rcases swap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exacts [back geo g m lu lv,back geo g m lv lu]
  have z : G.degree (B 2) = 5 := y.symm ▸ f.right.tip
  have swing : Compare R E (dart f.common.symm) (dart f.join) 2 2 := by
    have read (k l : V) (kl : G.Adj k l) (jk : G.Adj j k) (jl : G.Adj j l)
        (K : k = B 5 ∨ k = B 6) (L : l = B 5 ∨ l = B 6) :
        Compare R E (dart jk) (dart jl) 2 2 := by
      rcases K with rfl|rfl <;> rcases L with rfl|rfl
      exacts [(kl.ne rfl).elim,.triangle g z free 3 4,
        .triangle g z free 4 3,(kl.ne rfl).elim]
    exact read _ _ f.hw f.common.symm f.join (far h f.common.symm f.hu f.hv)
      (far w f.join f.wu f.wv)
  have turn : Lead R E (dart f.join) (dart f.hw) :=
    .trans (.flip _) (.trans (.five (.inr (.inr (.inl rfl))) f.joint f.join.symm f.hw.symm)
      (.flip _))
  exact (Compare.follow (.flip (dart f.common))).join (swing.join (.follow turn))

theorem Hook.repair [Finite V] (atlas : Triple.Atlas R) (cuts : Disks R)
    (sevens : Opposite.Cuts R) (f : Hook G h j w x u v t) :
    ∃ a, G.Adj h a ∧ ∀ p, Defect G h a p →
      ∃ q, Vertex.Route (erase G (seven h j w x u v t)) p q ∧ Vertex.Proper G q := by
  let E := seven h j w x u v t
  have geo := atlas.geo
  have pair : ∃ a : V × V, ∃ b, Triangle.Rows R a.1 a.2 h b ∧ (a = (w,x) ∨ a = (x,w)) := by
    rcases geo.triangle_facial _ _ _ f.hw f.wx f.hx.symm with c|c
    · obtain ⟨l,r,l0,l1⟩ := RimAt.start geo f.hub c
      obtain ⟨b,g,-⟩ := Triangle.glue geo r (l0.symm ▸ f.other) (l1.symm ▸ f.joint)
      rw [l0,l1] at g
      exact ⟨(x,w),b,g,.inr rfl⟩
    obtain ⟨l,r,l0,l1⟩ := RimAt.start geo f.hub c
    obtain ⟨b,g,-⟩ := Triangle.glue geo r (l0.symm ▸ f.joint) (l1.symm ▸ f.other)
    rw [l0,l1] at g
    exact ⟨(w,x),b,g,.inl rfl⟩
  obtain ⟨a,b,g,side⟩ := pair
  have sw : E w := .inr (.inr (.inl rfl))
  have sx : E x := .inr (.inr (.inr (.inl rfl)))
  have supply : E a.1 ∧ E a.2 ∧ G.degree a.1 = 5 ∧ G.degree a.2 = 5 ∧ (w = a.1 ∨ w = a.2) := by
    rcases side with rfl|rfl
    exacts [⟨sw,sx,f.joint,f.other,.inl rfl⟩,⟨sx,sw,f.other,f.joint,.inr rfl⟩]
  obtain ⟨sa,sb,da,db,atW⟩ := supply
  have together : Lead R E (dart f.hw) (dart (g.c.spoke 0)) := by
    rcases side with rfl|rfl
    · exact .refl _
    exact Triple.same ⟨sw,f.joint⟩ ⟨sx,f.other⟩ f.wx _ _
  have via : Compare R E (dart f.common) (dart (g.c.spoke 0)) 2 2 :=
    (f.along geo).join (.follow together)
  have pick : ∃ i k : Fin 6, Triangle.third a.1 a.2 b i = j ∧
      (i = 2 ∧ k = 4 ∨ i = 5 ∧ k = 3) := by
    rcases flank geo g f.common f.join.symm f.right.hub da db atW with e|e
    exacts [⟨2,4,e.symm,.inl ⟨rfl,rfl⟩⟩,⟨5,3,e.symm,.inr ⟨rfl,rfl⟩⟩]
  obtain ⟨i,k,eq,d⟩ := pick
  have axis : dart (g.c.spoke i) = dart f.common := SimpleGraph.Dart.ext _ _ (Prod.ext rfl eq)
  rw [← axis] at via
  exact ⟨_,g.c.spoke k,fun _ start => return_repair atlas cuts sevens g.c (.inl rfl) sa sb
    da db i k d via (by decide) le_rfl start⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Trinity
