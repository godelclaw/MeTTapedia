import MettapediaFourColor.LocalPortRegionClash

/-!
# When choices of different partners can safely be combined

Collect every edge spared by at least one partner. For a sign choice
that realizes every possible zero, a path through these edges suffices.
Label the faces in the zero component of one tip. Its jump is constant
along ordinary spared edges. At an extra edge both opposite corners
have sign one, so even this edge preserves the jump.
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

def pooled (K F : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj i j := ∃ H, Partner K F H x y ∧ (K \ H).Adj i j
  symm := by
    constructor
    rintro i j ⟨_,q,e⟩
    exact ⟨_,q,e.symm⟩
  loopless := ⟨fun _ a => a.choose_spec.2.ne rfl⟩

theorem Sheet.constant (p : Sheet D F d N B) (e : (seams D N).Reachable u v) : B u = B v :=
  congrArg Prod.fst (Flat.constant (p := fun a => (B a,0))
    (fun b t => Prod.ext ((p.read b).mp t) rfl) e)

include sphere g in
theorem Sheet.off (p : Sheet D F d N B) {e : K.Dart}
    (m : N.Adj e.fst e.snd) : B (tip D e) ≠ B (left D e) := by
  have r := around_rho D sphere g
  let z := back (around D) e.fst e.snd
  have a : K.Adj e.fst z := r.near (r.near e.adj)
  have no : ¬ N.Adj e.fst z := fun b =>
    (r.three g e.adj).1 (p.partner.second.unique b m)
  have diff := mt (p.read ⟨(_,z),a⟩).mpr no
  have eq : outer D ⟨(_,z),a⟩ = left D e := by
    refine (rotated D a).symm.trans ?_
    exact congrArg (left D) (Dart.ext _ _ (Prod.ext rfl (r.three g e.adj).2.2))
  rw [eq] at diff
  exact diff

include sphere g in
theorem Largest.extra (b : Largest D F d B) (p : Sheet D F d N B)
    {e : K.Dart} (m : N.Adj e.fst e.snd) (a : (pooled K F d.fst d.snd).Adj e.fst e.snd) :
    tag D N (tip D d) (tip D e) = 0 := by
  obtain ⟨M,q,_,off⟩ := a
  obtain ⟨E,k⟩ := sheet sphere g q
  have diff := mt (k.read e).mpr off
  have z : B (left D e) = 0 := by
    rcases (show ∀ x y : F2, x ≠ y → x = 0 ∨ y = 0 by decide) _ _ diff with f|f
    · exact b k _ f
    exact ((p.read e).mp m).trans (b k _ f)
  apply ite_eq_right
  intro path
  exact p.off sphere g m (((p.constant path).symm.trans (p.low sphere g)).trans z.symm)

include sphere g in
theorem Largest.carry (b : Largest D F d B) (p : Sheet D F d N B)
    (a : (pooled K F d.fst d.snd).Adj i j) :
    loadAt D N (tag D N (tip D d)) i = loadAt D N (tag D N (tip D d)) j := by
  by_cases m : N.Adj i j
  · let e : K.Dart := ⟨(i,j),p.partner.second.sub m⟩
    have s := tag_flat (D := D) (M := N) (tip D d)
    rw [corner_sum sphere g p.partner.second s m,
      corner_sum sphere g p.partner.second s m.symm]
    exact congrArg₂ (· + ·) (s.same e.adj m)
      ((b.extra sphere g p (e := e) m a).trans
        (b.extra sphere g p (e := e.symm) m.symm a.symm).symm)
  exact Region.carry sphere g p.partner.second (tag_flat _) ⟨a.choose_spec.2.1,m⟩

end Bank

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
