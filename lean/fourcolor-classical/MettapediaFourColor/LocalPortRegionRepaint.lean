import MettapediaFourColor.LocalPortRegionSign

/-!
# All choices at a fixed mark

Flip a sign simultaneously on each selected F-region. Leave the
regions at the mark and its two opposite corners fixed. The cut is
automatically alternating for the second matching. This construction
recovers every possible partner at the same mark.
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
namespace Bank
variable {d : K.Dart} {B E J : Face D → F2} {u v : Face D} {N : SimpleGraph V}

structure Change (D : Data K) (F : SimpleGraph V) (d : K.Dart) (J : Face D → F2) : Prop where
  constant : ∀ ⦃u v⦄, (seams D F).Reachable u v → J u = J v
  base : J (left D d) = 0
  first : J (tip D d) = 0
  second : J (tip D d.symm) = 0

include sphere g in
theorem Sheet.difference (h : Sheet D F d N B) (k : Sheet D F d H E) :
    Change D F d (B+E) := by
  refine ⟨fun _ _ c => h.relative k c,?_,?_,?_⟩
  · rw [Pi.add_apply,h.base,k.base]; decide
  · rw [Pi.add_apply,h.low sphere g,k.low sphere g,zero_add]
  rw [Pi.add_apply,h.reverse.low sphere g,k.reverse.low sphere g,zero_add]

theorem Change.same (a : Change D F d J) (e : K.Dart) (f : F.Adj e.fst e.snd) :
    J (left D e) = J (outer D e) := a.constant (across e f)

include sphere g in
theorem Change.legal (a : Change D F d J) (h : Sheet D F d N B) : Legal D N J := by
  intro e m b
  by_cases f : F.Adj e.fst e.snd
  · have eq := (h.partner.shared _ _).mp ⟨f,m⟩
    rcases (dart_edge_eq_iff _ _).mp eq with rfl|rfl
    · exact a.first.trans a.base.symm
    exact a.second.trans (a.base.symm.trans (a.same d h.partner.mark.1))
  have p : Flat D F (fun u => (J u,0)) :=
    fun r n => Prod.ext (a.same r n) rfl
  exact congrArg Prod.fst (p.third sphere g h.partner.first (d := e) f (Prod.ext b rfl))

include sphere g in
theorem Change.repaint (a : Change D F d J) (h : Sheet D F d N B) :
    Sheet D F d (exchange N (free D J)) (B + J) := by
  have full := ((legal_iff sphere g h.partner.second).mp (a.legal sphere g h)).full
    h.partner.second
  have unchanged {i j} (f : F.Adj i j) :
      (exchange N (free D J)).Adj i j ↔ N.Adj i j := by
    let e : K.Dart := ⟨(i,j),h.partner.first.sub f⟩
    have off : ¬ (free D J).Adj i j := fun z => (free_at e).mp z (a.same e f)
    exact ⟨fun z => (z.resolve_right fun k => off k.1).1,fun v => .inl ⟨v,off⟩⟩
  refine ⟨⟨h.partner.first,full,d.adj,?_⟩,?_,?_⟩
  · intro i j
    rw [← h.partner.shared]
    exact ⟨fun t => ⟨t.1,(unchanged t.1).mp t.2⟩,fun t => ⟨t.1,(unchanged t.1).mpr t.2⟩⟩
  · intro e
    change (N.Adj e.fst e.snd ∧ ¬(free D J).Adj e.fst e.snd ∨
      (free D J).Adj e.fst e.snd ∧ ¬N.Adj e.fst e.snd) ↔ _
    rw [h.read e,free_at e,Pi.add_apply,Pi.add_apply]
    exact (show ∀ x y v w : F2, (x = y ∧ ¬ v ≠ w ∨ v ≠ w ∧ ¬x = y) ↔
      x+v = y+w by decide) _ _ _ _
  rw [Pi.add_apply,a.base,add_zero,h.base]

end Bank

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
