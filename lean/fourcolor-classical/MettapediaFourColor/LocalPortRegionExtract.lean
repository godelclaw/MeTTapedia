import MettapediaFourColor.LocalPortRegionPool

/-!
# Extract one successful partner from a path with mixed witnesses

If the unpinned regions are singletons, take a path whose edges can
each be spared individually. There is one complete partner joining
the ends. Its joining path may be different from the one supplied.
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

include sphere g in
theorem Largest.finish (b : Largest D F d B) (p : Sheet D F d N B)
    (h : (pooled K F d.fst d.snd).Reachable d.fst d.snd) : Ready K N := by
  let z := tag D N (tip D d)
  have carry : ∀ i j, (pooled K F d.fst d.snd).Adj i j →
      loadAt D N z i = loadAt D N z j := fun _ _ e => b.carry sphere g p e
  have same_load {x y : V} (t : (pooled K F d.fst d.snd).Reachable x y) :
      loadAt D N z x = loadAt D N z y := by
    rw [reachable_iff_reflTransGen] at t
    induction t with
    | refl => rfl
    | tail _ a ih => exact ih.trans (carry _ _ a)
  have eq := same_load h
  have q := p.partner.symm
  have zero : (∑ f ∈ oddFaces D, z f) = 0 := by
    rw [at_mark sphere g q (tag_flat _),ink_zero]
    exact eq
  have same := (ink_zero _ _).mp ((poles sphere g q (tag_flat (tip D d))).symm.trans zero)
  change tag D N (tip D d) (tip D d) = tag D N (tip D d) (tip D d.symm) at same
  apply (connection sphere g q).mpr
  change (seams D N).Reachable (tip D d) (tip D d.symm)
  by_contra no
  rw [tag,tag,ite_eq_left (Reachable.refl _),ite_eq_right no] at same
  exact (by decide : ((0,1) : Ink) ≠ 0) same

include sphere g in
theorem pooled_iff (z : Separate D F d) (s : Site K F d.fst d.snd) :
    (pooled K F d.fst d.snd).Reachable d.fst d.snd ↔
      ∃ M, Partner K F M d.fst d.snd ∧ Ready K M := by
  constructor
  · intro h
    obtain ⟨N,q⟩ := s
    obtain ⟨_,p⟩ := sheet sphere g q
    obtain ⟨M,_,u,b⟩ := z.maximize sphere g p
    exact ⟨M,u.partner,b.finish sphere g u h⟩
  rintro ⟨M,p,a⟩
  exact ((Five.ready_iff sphere g p.symm).mp a).mono (fun _ _ e => ⟨_,p,e⟩)

include sphere g in
theorem Separate.simple (z : Separate D F d) (p : Sheet D F d N B) :
    (pooled K F d.fst d.snd).Reachable d.fst d.snd ↔
      Joins d {u | B u = 0 ∨ ¬ PinnedAt D F d u} := by
  obtain ⟨M,E,h,b⟩ := z.maximize sphere g p
  have eq : {u | B u = 0 ∨ ¬ PinnedAt D F d u} = {u | E u = 0} := by
    ext u
    exact (possible sphere g p).symm.trans
      ⟨fun ⟨_,_,a,f⟩ => b a _ f,fun t => ⟨_,_,h,t⟩⟩
  rw [eq]
  exact ⟨fun e => h.joins sphere g (b.finish sphere g h e),fun j =>
    (pooled_iff sphere g z ⟨_,p.partner⟩).mpr ⟨_,h.partner,j.finish sphere g h (fun _ e => e)⟩⟩

end Bank

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
