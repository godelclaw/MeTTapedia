import MettapediaFourColor.LocalCapShore
import MettapediaFourColor.LocalDualBypass

/-!
# A pentagon at a marked edge rules out a five-edge barrier

The pentagon can be any five-cycle. If all matching edges at one
marked cycle go to the other, the two complementary components on the
other matching force the turn of the pentagon. A cut with a shore of
as many vertices as crossing edges has precisely this property.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H : SimpleGraph V} {x y : V}

def Five (G : SimpleGraph V) (x y : V) :=
  ∃ r s a, G.Adj x r ∧ G.Adj r s ∧ G.Adj s a ∧ G.Adj a y

theorem Five.rev (b : Five G x y) : Five G y x := by
  obtain ⟨r,s,a,l,m,n,h⟩ := b
  exact ⟨a,s,r,h.symm,n.symm,m.symm,l.symm⟩

variable [Fintype V]

theorem saturated (p : Partner G F H x y)
    (S : V → Prop) [DecidablePred S] (xs : S x) (ys : ¬S y)
    (crossing : ∀ i j, G.Adj i j → (Site G F i j ↔ ¬(S i ↔ S j)))
    (tight : (Finset.univ.filter S).card ≤ size (marks G F)) :
    AllSpokes G F x y := by
  classical
  have side (u v : V) (path : (G \ F).Reachable u v) (a : S u) : S v := by
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact a
    | @tail j k _ e ih =>
      by_contra n
      exact e.2 (sub ((crossing j k e.1).mpr (fun t => n (t.mp ih))))
  intro u v ru e
  have left := side x u ru xs
  have right : ¬S v := by
    intro sv
    choose f hit using p.first.hit
    let A := (Finset.univ.filter S).erase u
    have parts : (marks G F).edgeFinset ⊆ A.image (fun i => s(i,f i)) := by
      have take (i j : V) (h : S i) (k : ¬S j) (edge : F.Adj i j) :
          s(i,j) ∈ A.image (fun i => s(i,f i)) := by
        have n : i ≠ u := by
          rintro rfl
          exact k (p.first.unique e edge ▸ sv)
        exact Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr
          ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,by rw [p.first.unique (hit i) edge]⟩
      rintro ⟨i,j⟩ z
      have m : Site G F i j := mem_edgeFinset.mp z
      have b := m.choose_spec.mark.1
      have diff := (crossing i j (p.first.sub b)).mp m
      by_cases h : S i
      · exact take i j h (fun k => diff (iff_of_true h k)) b
      change s(i,j) ∈ A.image (fun i => s(i,f i))
      rw [Sym2.eq_swap]
      exact take j i (Classical.byContradiction fun k => diff (iff_of_false h k)) h b.symm
    have lt := Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u,left⟩)
    exact (not_lt_of_ge (tight.trans ((Finset.card_le_card parts).trans Finset.card_image_le))) lt
  obtain ⟨_,q⟩ := (crossing u v (p.first.sub e)).mpr (fun t => right (t.mp left))
  have no : ¬(G \ F).Reachable x y := fun h => ys (side _ _ h xs)
  rcases (p.link no q).2 with ⟨_,k⟩|⟨a,_⟩
  · exact k
  exact (right (side _ _ a xs)).elim

variable [DecidableEq V] [DecidableRel G.Adj] {D : Data G}
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

omit [DecidableEq V] in
/-- The two complementary cycles at opposite ends of the mark,
taken from different matchings, must intersect if a pentagon
exchange fails. This implication does not need the embedding. -/
theorem Five.exchange_of_disjoint (five : Five G x y) (g : Geometry G)
    (p : Partner G F H x y)
    (avoid : ∀ i, (G \ F).Reachable x i → ¬(G \ H).Reachable y i) : Success G F := by
  have n : ¬(G \ F).Reachable x y := fun t => avoid y t (.refl _)
  obtain ⟨r,s,b,xr,rs,sb,by'⟩ := five
  have ry : r ≠ y := by rintro rfl; exact g.triangle rs sb by'
  have bx : b ≠ x := by rintro rfl; exact g.triangle xr rs sb
  have sx : s ≠ x := by rintro rfl; exact g.triangle sb by' p.edge.symm
  have sy : s ≠ y := by rintro rfl; exact g.triangle xr rs p.edge.symm
  have br : b ≠ r := by rintro rfl; exact g.triangle xr by' p.edge.symm
  have l := p.off_arm xr ry
  have k := p.rev.off_arm by'.symm bx
  have point : F.Adj r s := by
    by_contra off
    have onC := l.reachable.trans (show (G \ F).Adj r s from ⟨rs,off⟩).reachable
    by_cases f : F.Adj s b
    · exact avoid _ onC ((p.rev.symm.off_arm by'.symm bx).reachable.trans
        (p.off_other f sx sy).symm.reachable)
    exact n ((onC.trans (show (G \ F).Adj s b from ⟨sb,f⟩).reachable).trans k.symm.reachable)
  have bend : Bend G F x y r s b :=
    ⟨l,point,k,⟨sb.symm,fun h => br (p.first.unique h.symm point.symm)⟩,
      sy.symm,⟨bx,by'.ne⟩,⟨br,sb.ne.symm⟩,ry,sx⟩
  exact bend.finish g p avoid

include sphere in
theorem AllSpokes.exchange (a : AllSpokes G F x y) (g : Geometry G)
    (p : Partner G F H x y) (five : Five G x y) : Success G F := by
  by_cases n : (G \ F).Reachable x y
  · exact ⟨_,_,_,p,.here n⟩
  by_cases m : (G \ H).Reachable x y
  · exact ⟨_,_,_,p,.step p (.here m)⟩
  have avoid := a.avoid sphere g p n m
  exact five.exchange_of_disjoint g p avoid

include sphere in
theorem seven_or_finish (g : Geometry G) (p : Partner G F H x y)
    (five : Five G x y) (b : Barrier G F x y) :
    Success G F ∨ 7 ≤ size (marks G F) := by
  rcases b.shape with h|⟨eq,h|h⟩
  · exact .inr h
  · have t := saturated p (shore G F x) (.refl _) b.stop
      (fun _ _ => cut p b.stop) (h.trans_eq eq.symm)
    exact .inl (t.exchange sphere g p five)
  have t := saturated p.rev
    (fun i => ¬shore G F x i) b.stop (fun n => n (.refl _))
    (fun _ _ e => by rw [cut p b.stop e]; tauto) (h.trans_eq eq.symm)
  exact .inl (t.exchange sphere g p.rev five.rev)

end
end FourColor.Augment.Local.Cap
