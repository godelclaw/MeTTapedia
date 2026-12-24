import MettapediaFourColor.LocalPortRegionCommon

/-!
# Five mutually exclusive locations for a missed demand

On a pentagon, a matching that has two possible marks occupies a pair
of alternating edges. Each missed test forces that pair even in
matchings reached by completely different exchanges.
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

structure Cycle (K : SimpleGraph V) (w : Fin 5 → V) : Prop where
  edge : ∀ a, K.Adj (w a) (w (a+1))
  skip : ∀ a, w a ≠ w (a+2)

def Active (K M : SimpleGraph V) (w : Fin 5 → V) (a : Fin 5) :=
  Site K M (w a) (w (a+1)) ∧ Site K M (w (a+2)) (w (a+3))

def Occupies (M : SimpleGraph V) (w : Fin 5 → V) (a : Fin 5) :=
  M.Adj (w a) (w (a+1)) ∧ M.Adj (w (a+2)) (w (a+3))

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Active.full (f : Active K M w a) : Local.Full K M := f.1.choose_spec.first

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Active.occupies (f : Active K M w a) : Occupies M w a :=
  ⟨f.1.choose_spec.mark.1,f.2.choose_spec.mark.1⟩

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Cycle.exclusive (r : Cycle K w) (n : Local.Full K N)
    (u : Occupies N w a) (v : Occupies N w b) : a = b := by
  have one {i j : Fin 5} (l : N.Adj (w i) (w (i+1))) (h : N.Adj (w j) (w (j+1)))
      (z : i+1 = j) : False := by
    subst j
    rw [add_assoc] at h
    exact r.skip i (n.unique l.symm h)
  have pick {i : Fin 5} (s : Occupies N w i) (j : Fin 5) (m : j = i ∨ j = i+2) :
      N.Adj (w j) (w (j+1)) := by
    rcases m with rfl|rfl
    · exact s.1
    rw [add_assoc]
    exact s.2
  by_contra ne
  obtain ⟨i,j,e,h,t⟩ := (show ∀ a b : Fin 5, a ≠ b →
    ∃ i j, (i = a ∨ i = a+2) ∧ (j = b ∨ j = b+2) ∧ (i+1 = j ∨ j+1 = i)
      by decide +kernel) a b ne
  exact t.elim (one (pick u i e) (pick v j h)) (one (pick v j h) (pick u i e))

include sphere g in
theorem forced_site (s : Site K M x y) (t : Demand D p)
    (h : Flat D M p) (n : Local.Full K N) (k : Flat D N p) : N.Adj x y := by
  obtain ⟨H,z⟩ := s
  let d : K.Dart := ⟨(x,y),z.edge⟩
  exact force sphere g (d := d) z t h N n k

include sphere g in
theorem Active.pin (f : Active K M w a) (t : Demand D p) (s : Flat D M p)
    (n : Local.Full K N) (k : Flat D N p) : Occupies N w a :=
  ⟨forced_site sphere g f.1 t s n k,forced_site sphere g f.2 t s n k⟩

include sphere g in
theorem Active.clears (r : Cycle K w) (f : Active K M w a) (u : Active K N w b)
    (ne : a ≠ b) : Clears D M N := by
  intro _ t h
  exact hits_iff.mpr fun k => ne (r.exclusive u.full (f.pin sphere g t h u.full k) u.occupies)

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
