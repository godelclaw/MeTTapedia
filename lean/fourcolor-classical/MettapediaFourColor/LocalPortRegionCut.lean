import MettapediaFourColor.LocalPortRegionCharge

/-!
# A triangle rule for a simultaneous change of matching

Choose a set of faces of the cubic sphere. In the dual triangle
at each vertex there is one marked side. If its ends have the
same membership, the third corner must have that membership too.
Exactly these cuts give alternating families of boundary circuits.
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
variable {B : Face D → F2}

def Legal (D : Data K) (M : SimpleGraph V) (B : Face D → F2) :=
  ∀ d : K.Dart, M.Adj d.fst d.snd →
    B (left D d) = B (outer D d) → B (corner D d.fst d.snd d.adj) = B (left D d)

theorem rotated (D : Data K) (e : K.Adj i j) :
    left D ⟨(i,around D i j),around_edge D e⟩ = left D ⟨(j,i),e.symm⟩ := by
  rw [← around_dart D e]
  exact dartOrbitFace_phi_eq D.toRotationSystem ⟨(j,i),e.symm⟩

include sphere g in
theorem cuts (B : Face D → F2) (e : K.Adj i j) :
    let d : K.Dart := ⟨(i,j),e⟩
    ((free D B).Adj i (around D i j) ↔ B (outer D d) ≠ B (corner D i j e)) ∧
    ((free D B).Adj i (back (around D) i j) ↔ B (corner D i j e) ≠ B (left D d)) := by
  intro d
  let a := around_edge D e
  have b : K.Adj i (back (around D) i j) := around_edge D a
  have z := ((around_rho D sphere g).three g e).2.2
  have last : left D ⟨(back (around D) i j,i),b.symm⟩ = left D d := by
    refine (rotated D b).symm.trans ?_
    exact congrArg (left D) (Dart.ext _ _ (Prod.ext rfl z))
  constructor
  · have eq := free_at (B := B) (D := D) ⟨(i,around D i j),a⟩
    change (free D B).Adj i (around D i j) ↔
      B (left D ⟨(i,around D i j),a⟩) ≠ B (left D ⟨(around D i j,i),a.symm⟩) at eq
    rw [rotated D e,← rotated D a] at eq
    exact eq
  have eq := free_at (B := B) (D := D) ⟨(i,back (around D) i j),b⟩
  change (free D B).Adj i (back (around D) i j) ↔ B (corner D i j e) ≠
    B (left D ⟨(back (around D) i j,i),b.symm⟩) at eq
  rw [last] at eq
  exact eq

include sphere g in
theorem triangle (m : Local.Full K M) :
    Legal D M B ↔ ∀ ⦃i j k⦄, (free D B).Adj i j → M.Adj i k → (free D B).Adj i k := by
  constructor
  · intro l i j k e f
    let d : K.Dart := ⟨(i,k),m.sub f⟩
    apply (free_at d).mpr
    intro same
    have eq := l d f same
    have r := around_rho D sphere g
    have t := r.three g (m.sub f)
    have z := cuts sphere g B (m.sub f)
    rcases list_three g (m.sub f) (r.near (m.sub f)) (r.near (r.near (m.sub f)))
      (r.away (m.sub f)).symm t.1.symm t.2.1.symm _ e.1 with h|h|h
    · exact (free_at d).mp (by rw [h] at e; exact e) same
    · exact z.1.mp (by rw [h] at e; exact e) (same.symm.trans eq.symm)
    exact z.2.mp (by rw [h] at e; exact e) eq
  intro old d e same
  by_contra n
  exact (free_at d).mp (old ((cuts sphere g B d.adj).2.mpr n) e) same

include sphere g in
theorem legal_iff (m : Local.Full K M) :
    Legal D M B ↔ Alternates K M (free D B) := by
  rw [triangle sphere g m]
  refine ⟨fun old => ⟨fun _ _ h => h.1,old,?_,?_⟩,fun h => h.old⟩
  · intro i j e
    obtain ⟨k,v⟩ := m.hit i
    have z := cuts sphere g B (m.sub v)
    have r := around_rho D sphere g
    have ne := (free_at (D := D) (B := B) ⟨(i,k),m.sub v⟩).mp (old e v)
    by_cases q : (free D B).Adj i (around D i k)
    · exact ⟨_,q,fun a => r.away (m.sub v) (m.unique a v)⟩
    refine ⟨_,z.2.mpr ?_,fun a => (r.three g (m.sub v)).1 (m.unique a v)⟩
    exact fun eq => q (z.1.mpr fun w => ne (w.trans eq).symm)
  intro i j k e f
  obtain ⟨l,h⟩ := m.hit i
  have r := around_rho D sphere g
  have t := r.three g (m.sub h)
  let d : K.Dart := ⟨(i,l),m.sub h⟩
  have z := cuts sphere g B (m.sub h)
  have pick (u) (a : (free D B \ M).Adj i u) :
      u = around D i l ∨ u = back (around D) i l :=
    (list_three g (m.sub h) (r.near (m.sub h)) (r.near (r.near (m.sub h)))
      (r.away (m.sub h)).symm t.1.symm t.2.1.symm _ a.1.1).resolve_left
        (fun eq => a.2 (eq.symm ▸ h))
  have no (a : (free D B).Adj i (around D i l))
      (b : (free D B).Adj i (back (around D) i l)) : False :=
    (show ∀ x y z : F2, x ≠ y → y ≠ z → z ≠ x → False by decide +kernel)
      _ _ _ ((free_at d).mp (old e.1 h)) (z.1.mp a) (z.2.mp b)
  rcases pick j e with u|u <;> rcases pick k f with v|v
  · exact u.trans v.symm
  · exact (no (u ▸ e.1) (v ▸ f.1)).elim
  · exact (no (v ▸ f.1) (u ▸ e.1)).elim
  exact u.trans v.symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
