import MettapediaFourColor.LocalCapWall
import MettapediaFourColor.LocalCapDetour

/-!
# Moving a mark around a pentagon beside a facial cycle

The pentagon is x-r-s-a-y-x. The old mark is xy, the alternative is rs.
If the old partner fails, the component at y avoids the entire facial
cycle through xr. Preserve that component except at ya. Its long path
from y to a now closes the detour for the new mark.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [local instance 2100] Subtype.fintype
variable {V : Type} {G F H K : SimpleGraph V} {x y r s a : V}

structure Bend (G F : SimpleGraph V) (x y r s a : V) : Prop where
  top : (G \ F).Adj x r
  spoke : F.Adj r s
  near : (G \ F).Adj y a
  far : (G \ F).Adj a s
  ends : y ≠ s
  old : Away x y a
  new : Away r s a
  turn : r ≠ y
  back : s ≠ x

def patch (G F : SimpleGraph V) (x y s a u : V) :=
  (G \ F).Reachable x u ∨ u = y ∨ u = s ∨ u = a

variable [Fintype V] [DecidableRel G.Adj]

namespace Bend

theorem forced (b : Bend G F x y r s a) (g : Geometry G)
    (p : Partner G F H x y) (q : Partner G F K r s) : H.Adj a s ∧ K.Adj a y := by
  have far := (alternate g p b.near b.far b.old b.ends).mpr
    (p.rev.symm.off_arm b.near.1 b.old.1).2
  have near := (alternate g q b.far.symm b.near.symm b.new b.ends.symm).mpr
    (q.rev.symm.off_arm b.far.1.symm b.new.1).2
  exact ⟨far,near⟩

/-- Only the two matchings being pasted must preserve the patch. -/
theorem splice (b : Bend G F x y r s a) (g : Geometry G)
    (p : Partner G F H x y) (q : Partner G F K r s) :
    Partner G F (paste H K (patch G F x y s a)) r s := by
  obtain ⟨far,near⟩ := b.forced g p q
  refine paste_partner p q (.inl (.refl _)) (.inr (.inl rfl)) (.inl b.top.reachable)
    (.inr (.inr (.inl rfl))) ?_
  rintro u v (c|rfl|rfl|rfl) h t
  · exact .inl (c.trans h.reachable)
  · rcases t with t|t
    · exact (h.2 ((p.second.unique t p.mark.2.symm).symm ▸ p.mark.1.symm)).elim
    exact .inr (.inr (.inr (q.second.unique t near.symm)))
  · rcases t with t|t
    · exact .inr (.inr (.inr (p.second.unique t far.symm)))
    exact (h.2 ((q.second.unique t q.mark.2.symm).symm ▸ b.spoke.symm)).elim
  exact .inr (t.elim (fun h => .inr (.inl (p.second.unique h far)))
    (fun h => .inl (q.second.unique h near)))

theorem return_path (b : Bend G F x y r s a) (g : Geometry G)
    (p : Partner G F H x y) (q : Partner G F K r s)
    (avoid : ∀ i, (G \ F).Reachable x i → ¬(G \ H).Reachable y i) :
    (G \ paste H K (patch G F x y s a)).Reachable y a := by
  apply detour (p.second.two g) (p.rev.symm.off_arm b.near.1 b.old.1)
  intro i j w e ne
  refine ⟨e.1,?_⟩
  rintro (⟨t,_,k⟩|⟨_,_,u⟩)
  · obtain ⟨_,near⟩ := b.forced g p q
    rcases t with z|rfl|rfl|rfl
    · exact avoid _ z w
    · exact ne (by rw [q.second.unique k near.symm])
    · have h := q.second.unique k q.mark.2.symm
      exact avoid _ b.top.reachable (w.trans (h ▸ e.reachable))
    exact ne (by rw [q.second.unique k near,Sym2.eq_swap])
  exact e.2 u

theorem finish (b : Bend G F x y r s a) (g : Geometry G)
    (p : Partner G F H x y) (avoid : ∀ i, (G \ F).Reachable x i → ¬(G \ H).Reachable y i) :
    Success G F := by
  by_cases path : (G \ F).Reachable x y
  · exact ⟨x,y,H,p,.here path⟩
  obtain ⟨_,q⟩ := p.move g path b.spoke b.top.reachable
    (b.near.reachable.trans b.far.reachable)
  have k := b.splice g p q
  have rx := k.symm.off_arm b.top.1.symm b.back.symm
  have xy := k.off_other p.mark.1 b.top.1.ne b.back.symm
  have sa := k.rev.symm.off_arm b.far.1.symm b.new.1
  exact ⟨_,_,_,k,.step k (.here (((rx.reachable.trans xy.reachable).trans
    (b.return_path g p q avoid)).trans sa.reachable.symm))⟩

/-- The other faces may have arbitrary sizes. The hypothesis on the
first rail mentions only the retained matching and the embedding. -/
theorem facial [DecidableEq V] {D : Data G}
    (b : Bend G F x y r s a) (g : Geometry G) (p : Partner G F H x y)
    (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
    (inside : ∀ i, (G \ F).Reachable x i → onSide D ⟨(x, r), b.top.1⟩ i)
    (outside : onSide D ⟨(r, x), b.top.1.symm⟩ y) : Success G F := by
  by_cases path : (G \ H).Reachable x y
  · exact ⟨_,_,_,p,.step p (.here path)⟩
  exact b.finish g p fun i e =>
    one_side sphere g p.second (p.symm.off_arm b.top.1 b.turn) (inside i e) outside path

end Bend
end
end FourColor.Augment.Local.Cap
