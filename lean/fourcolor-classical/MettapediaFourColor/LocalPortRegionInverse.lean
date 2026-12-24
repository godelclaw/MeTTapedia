import MettapediaFourColor.LocalPortRegionBalance

/-!
# Forward choices and a distinguished reversible choice

A state remembers both matchings. A turn is allowed to change every
free phase except for the protected outside choice. In the distinguished
turn all free phases are retained. The output determines its input,
including the old matching.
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
namespace Five
variable {w : Fin 5 → V} {a b : Fin 5} {N : SimpleGraph V}


open Cap

variable {s t u v : Stage K w}

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Stage.equal (a : s.pos = t.pos) (b : s.old = t.old) (c : s.now = t.now) :
    s = t := by
  cases s
  cases t
  cases a
  cases b
  cases c
  rfl

omit [Fintype V] in
instance Stage.finite [Finite V] : Finite (Stage K w) :=
  Finite.of_injective (fun s => (s.pos,s.old,s.now)) fun _ _ h =>
    Stage.equal (congrArg Prod.fst h) (congrArg (fun z => z.2.1) h)
      (congrArg (fun z => z.2.2) h)

def Stage.Split (s : Stage K w) :=
  ¬ (K \ s.now).Reachable (w s.pos) (w (s.pos+1))

def Allows (D : Data K) (s : Stage K w) (N : SimpleGraph V) :=
  Partner K s.now N (w (s.pos+2)) (w (s.pos+3)) ∧
  Same s.old N (around D (w (s.pos+4)) (w s.pos))

def CopiesTo (s : Stage K w) (N : SimpleGraph V) :=
  SameFree K s.now s.old N (w s.pos) (w (s.pos+1))

omit [Fintype V] [DecidableEq V] in
theorem Follows.allows (e : Follows D s t) : Allows D s t.now := ⟨e.pair,e.hold⟩

include sphere g in
theorem distinguished (r : Facial D w) (h : s.Split) :
    ∃ N, Allows D s N ∧ CopiesTo s N := by
  obtain ⟨N,⟨q,f⟩,_⟩ := restore g s.pair h s.openNext
  exact ⟨N,⟨q,retained sphere g (r _) s.pair h q f⟩,f⟩

omit [Fintype V] [DecidableEq V] in
theorem Follows.inputs (e : Follows D s t) (f : Follows D u t) :
    s.pos = u.pos ∧ s.now = u.now := by
  exact ⟨add_right_cancel (e.mark.symm.trans f.mark),e.keep.symm.trans f.keep⟩

omit [Fintype V] [DecidableEq V] in
theorem Follows.interchange (e : Follows D s t) (f : Follows D u t)
    (a : Allows D s N) : Allows D u N := by
  obtain ⟨h,b⟩ := e.inputs f
  unfold Allows
  rw [← h,← b]
  refine ⟨a.1,fun v q => a.2 v ?_⟩
  have keep := f.hold
  rw [← h] at keep
  obtain ⟨d,r⟩ := s.pair.second.hit (around D (w (s.pos+4)) (w s.pos))
  exact t.pair.first.unique (e.hold d r) (keep v q) ▸ r

omit [DecidableEq V] in
include g in
theorem Follows.inject (e : Follows D s t) (f : Follows D u t)
    (a : CopiesTo s t.now) (b : CopiesTo u t.now) : s = u := by
  obtain ⟨i,j⟩ := e.inputs f
  have q := u.pair
  unfold CopiesTo at b
  rw [← i,← j] at q b
  apply Stage.equal i _ j
  apply recover g s.pair q
  exact fun x y d => (a x y d).trans (b x y d).symm

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
