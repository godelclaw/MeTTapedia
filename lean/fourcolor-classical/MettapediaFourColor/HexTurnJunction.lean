import MettapediaFourColor.HexTurnMerge

/-!
# An obstruction on degree-five sites must branch or contain a three-site chain
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Vertex.Exchange.Star.Double
open FourColor.Augment.Local.Port.Height.Flood
open FourColor.Augment.Local.Straight.Surround.Toll Fin.NatCast
variable {V : Type} {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  {p q : V} {z : Fin 8 → V}

open FourColor.Augment.Local.Port.Dual.Moment
variable {l r : V → F2} {x y : V}

section
omit [G.LocallyFinite]

theorem outside_edge (s : WeakField G l) (t : WeakField G r) (d : l x ≠ r x)
    {u v} (a : G.Adj x u) (b : G.Adj u v) (c : G.Adj x v)
    (u0 : l u = r u) (v0 : l v = r v) : l u ≠ l v := by
  apply varied_edge d (s a b c.symm)
  rw [u0,v0]
  exact t a b c.symm

theorem odd_pentagon (a : Fin 5 → F2) (f : ∀ i, a i ≠ a (i + 1)) : False := by
  have two (i : Fin 5) : a i = a (i+1+1) := common_bit (f i).symm (f (i+1))
  exact f 4 (((two 0).trans (two 2)).symm)

end

/-- At a degree-five site a change of first bit forces a neighbouring
change, since otherwise the five neighbours would alternate. -/
theorem follow [Finite V] (geo : WheelGeometricDomain.Data R)
    (s : WeakField G l) (t : WeakField G r) (d : l x ≠ r x) (deg : G.degree x = 5) :
    ∃ y, G.Adj x y ∧ l y ≠ r y := by
  obtain ⟨y,e⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [deg]; decide)
  obtain ⟨a,w,_⟩ := RimAt.around geo deg e
  by_contra! no
  exact odd_pentagon (l ∘ a) (fun i => outside_edge s t d (w.spoke i)
    (w.edge geo.triangular i) (w.spoke (i+1))
    (no _ (w.spoke i)) (no _ (w.spoke (i+1))))

/-- An induced path of two edges or a triangle in the changed set. -/
def JunctionAt (G : SimpleGraph V) (l r : V → F2) :=
  ∃ x y z, l x ≠ r x ∧ l y ≠ r y ∧ l z ≠ r z ∧ G.Adj x y ∧ G.Adj x z ∧ y ≠ z

/-- Orient the changed pairs by the first proposal. -/
abbrev Heads (l r : V → F2) := {v // l v ≠ r v ∧ l v = 0}

theorem pairs_of_heads [Finite V] (geo : WheelGeometricDomain.Data R)
    (s : WeakField G l) (t : WeakField G r)
    (five : ∀ w, l w ≠ r w → G.degree w = 5) (no : ¬JunctionAt G l r) :
    ∃ d : Heads l r → Fin 8 → V, ArrayOfPairs R d ∧
      (∀ w, removed d w ↔ l w ≠ r w) := by
  classical
  have only {u v w} (du : l u ≠ r u) (dv : l v ≠ r v) (dw : l w ≠ r w)
      (uv : G.Adj u v) (uw : G.Adj u w) : v = w :=
    Classical.byContradiction fun ne => no ⟨_,_,_,du,dv,dw,uv,uw,ne⟩
  have cross {u v} (du : l u ≠ r u) (dv : l v ≠ r v) (uv : G.Adj u v) : l u ≠ l v := by
    obtain ⟨z,h,rfl,rfl⟩ := read geo uv (five _ du) (five _ dv)
    have q := row_twin geo h
    have e : G.Adj (z 0) (z 2) := (q.one _).mpr (by simp)
    have f : G.Adj (z 1) (z 2) := (q.two _).mpr (by simp)
    have fix : l (z 2) = r (z 2) := by
      by_contra v
      exact f.ne (only du dv v uv e)
    intro eq
    have eq' : r (z 0) = r (z 1) := common_bit du (eq.symm ▸ dv)
    have one := s uv f e.symm eq
    have two := t uv f e.symm eq'
    rw [← fix] at two
    exact dv (common_bit one.symm two.symm)
  have link (i : Heads l r) := follow geo s t i.property.1 (five _ i.property.1)
  choose q b m using link
  have turn (i : Heads l r) : l (q i) ≠ 0 :=
    fun e => cross i.property.1 (m i) (b i) (i.property.2.trans e.symm)
  have get (i : Heads l r) := read geo (b i) (five _ i.property.1) (five _ (m i))
  choose d chart u v using get
  have inside {i : Heads l r} {w} : core (d i) w ↔ w = i.val ∨ w = q i := by
    rw [core,u,v]
  have dy {i : Heads l r} {w} (a : core (d i) w) : l w ≠ r w := by
    rcases inside.mp a with rfl|rfl
    · exact i.property.1
    exact m i
  have uniq {i j : Heads l r} {w} (a : core (d i) w) (c : core (d j) w) : i = j := by
    apply Subtype.ext
    rcases inside.mp a with rfl|rfl
    · rcases inside.mp c with e|e
      · exact e
      exact (turn j ((congrArg l e.symm).trans i.property.2)).elim
    rcases inside.mp c with e|e
    · exact (turn i ((congrArg l e).trans j.property.2)).elim
    exact only (m i) i.property.1 j.property.1 (b i).symm (e.symm ▸ (b j).symm)
  have around {i : Heads l r} {w a} (cw : core (d i) w) (da : l a ≠ r a)
      (e : G.Adj w a) : core (d i) a := by
    apply inside.mpr
    rcases inside.mp cw with rfl|rfl
    · exact .inr (only i.property.1 da (m i) e (b i))
    exact .inl (only (m i) da i.property.1 e (b i).symm)
  refine ⟨d,⟨chart,?_⟩,?_⟩
  · intro i j n x y a c
    exact ⟨fun e => n (uniq a (e.symm ▸ c)),fun e => n (uniq (around a (dy c) e) c)⟩
  intro w
  constructor
  · rintro ⟨i,a⟩
    exact dy a
  intro dw
  by_cases z : l w = 0
  · exact ⟨⟨w,dw,z⟩,inside.mpr (.inl rfl)⟩
  obtain ⟨x,e,dx⟩ := follow geo s t dw (five _ dw)
  have zx := common_bit (cross dw dx e) z
  let i : Heads l r := ⟨x,dx,zx⟩
  exact ⟨i,inside.mpr (.inr (only dx dw (m i) e.symm (b i)))⟩

end
end FourColor.HexTurn
