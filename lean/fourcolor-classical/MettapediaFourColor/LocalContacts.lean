import MettapediaFourColor.AugmentTait
import MettapediaFourColor.LocalBalance

/-!
# Two free vertices from opposite phases

Keep the common arm colour off the exceptional edge, discarding one
arm at each end. If their exterior ends have opposite signs in the
two-colour remainder, the new three-edge path between them alternates.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {x y u v i j : V}
  {a : Ink} {f : Sym2 V → Ink}

def contacts (G : SimpleGraph V) (f : Sym2 V → Ink) (a : Ink)
    (u v : V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ f s(i,j) = a ∧ (i ≠ u ∧ i ≠ v) ∧ (j ≠ u ∧ j ≠ v)
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.1,h.2.2.2,h.2.2.1⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def ContactSigns (G : SimpleGraph V) (f : Sym2 V → Ink) (a : Ink) (q : V → F2) :=
  ∀ i j, (tracks G f a).Adj i j → q i ≠ q j

/-- The gap, both removed arms, and the complete colouring of the
remaining two-colour tracks are retained with the legal state. -/
def Spare (G : SimpleGraph V) [Fintype V] :=
  ∃ x y u v f a q p, EqualArms G x y f a ∧
    G.Adj x u ∧ u ≠ y ∧ G.Adj y v ∧ v ≠ x ∧ ContactSigns G f a q ∧
    q u ≠ q v ∧ State G (contacts G f a u v) p ∧
    Finset.univ.filter (Free (contacts G f a u v)) = {u,v}

variable [Fintype V] [DecidableRel G.Adj]

theorem EqualArms.other (g : Geometry G) (s : EqualArms G x y f a)
    (xu : G.Adj x u) (uy : u ≠ y) (yv : G.Adj y v) (vx : v ≠ x) :
    ∃ t, ∀ j, (contacts G f a u v).Adj x j ↔ j = t := by
  obtain ⟨t,ty,tu,all⟩ := last_neighbor g s.edge xu uy.symm
  have xv := g.triangle s.edge yv
  refine ⟨t,fun j => ⟨fun h => ?_,fun h => ?_⟩⟩
  · have jy : j ≠ y := by
      rintro rfl
      exact s.live (h.2.1.symm.trans ((s.zero _ _ s.edge).mpr rfl))
    exact (((all j).mp h.1).resolve_left jy).resolve_right h.2.2.2.1
  subst j
  have e := (all t).mpr (.inr (.inl rfl))
  exact ⟨e,s.left _ e ty,⟨xu.ne,vx.symm⟩,
    tu,fun k => xv (k ▸ e.symm)⟩

theorem EqualArms.hit (g : Geometry G) (s : EqualArms G x y f a)
    (out : ¬(i = x ∨ i = y)) : ∃ j, G.Adj i j ∧ f s(i,j) = a := by
  obtain ⟨j,k,l,jk,jl,kl,t⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree i).trans (g.incidentDegree i))
  have ij : G.Adj i j := by rw [← mem_neighborFinset,t]; simp
  have ik : G.Adj i k := by rw [← mem_neighborFinset,t]; simp
  have il : G.Adj i l := by rw [← mem_neighborFinset,t]; simp
  have use : ∀ a u v w : Ink, a ≠ 0 → u ≠ 0 → v ≠ 0 → w ≠ 0 →
      u + (v + w) = 0 → u = a ∨ v = a ∨ w = a := by decide +kernel
  rcases use _ _ _ _ s.live (s.nonzero out ij) (s.nonzero out ik) (s.nonzero out il)
      (s.sum _ _ _ _ ij ik il jk jl kl) with r|r|r
  · exact ⟨_,ij,r⟩
  · exact ⟨_,ik,r⟩
  exact ⟨_,il,r⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem contacts.rev (G : SimpleGraph V) (f : Sym2 V → Ink) (a : Ink) (u v : V) :
    contacts G f a v u = contacts G f a u v := by
  ext
  simp only [contacts,and_comm (a := _ ≠ u) (b := _ ≠ v)]

theorem EqualArms.spare (g : Geometry G) (s : EqualArms G x y f a)
    (xu : G.Adj x u) (uy : u ≠ y) (yv : G.Adj y v) (vx : v ≠ x)
    {q : V → F2} (d : ContactSigns G f a q) (ne : q u ≠ q v) : Spare G := by
  let M := contacts G f a u v
  obtain ⟨t,ht⟩ := s.other g xu uy yv vx
  obtain ⟨w,hw⟩ := s.rev.other g yv vx xu uy
  rw [contacts.rev] at hw
  have ux : ¬ (u = x ∨ u = y) := not_or.mpr ⟨xu.ne.symm,uy⟩
  have vy : ¬ (v = x ∨ v = y) := not_or.mpr ⟨vx,yv.ne.symm⟩
  have left : f s(u,x) = a := by rw [Sym2.eq_swap,s.left _ xu uy]
  have right : f s(v,y) = a := by rw [Sym2.eq_swap,s.right _ yv vx]
  have link {i j : V} (out : ¬ (i = x ∨ i = y)) (e : G.Adj i j) (c : f s(i,j) = a)
      (nu : i ≠ u) (nv : i ≠ v) : M.Adj i j := by
    have r : f s(j,i) = a := by rw [Sym2.eq_swap,c]
    refine ⟨e,c,⟨nu,nv⟩,?_,?_⟩
    · rintro rfl
      exact out (.inl (s.distinct g ux e.symm xu.symm (r.trans left.symm)))
    rintro rfl
    exact out (.inr (s.distinct g vy e.symm yv.symm (r.trans right.symm)))
  let p := fun i => if i = x then q v else if i = y then q u else q i
  have px : p x = q v := by simp [p]
  have py : p y = q u := by simp [p,s.edge.ne.symm]
  have off {i} (o : ¬ (i = x ∨ i = y)) : p i = q i := by
    simp [p,(not_or.mp o).1,(not_or.mp o).2]
  have atX {j} (e : G.Adj x j) (m : ¬ M.Adj x j) : p x ≠ p j := by
    by_cases h : j = y
    · rw [h,px,py]; exact ne.symm
    have eq : j = u := Classical.byContradiction fun k => m
      ⟨e,s.left _ e h,⟨xu.ne,vx.symm⟩,k,fun r => g.triangle s.edge yv (r ▸ e.symm)⟩
    rw [eq,off ux,px]; exact ne.symm
  have atY {j} (e : G.Adj y j) (m : ¬ M.Adj y j) : p y ≠ p j := by
    by_cases h : j = x
    · rw [h,px,py]; exact ne
    have eq : j = v := Classical.byContradiction fun k => m
      ⟨e,s.right _ e h,⟨uy.symm,yv.ne⟩,fun r => g.triangle s.edge.symm xu (r ▸ e.symm),k⟩
    rw [eq,off vy,py]; exact ne
  refine ⟨x,y,u,v,f,a,q,p,s,xu,uy,yv,vx,d,ne,⟨fun _ _ h => h.1,?_,?_⟩,?_⟩
  · intro i j k l r
    by_cases o : i = x ∨ i = y
    · rcases o with rfl|rfl
      · exact ((ht _).mp l).trans ((ht _).mp r).symm
      exact ((hw _).mp l).trans ((hw _).mp r).symm
    exact s.distinct g o l.1 r.1 (l.2.1.trans r.2.1.symm)
  · intro i j e n
    by_cases oi : i = x ∨ i = y
    · rcases oi with rfl|rfl
      · exact atX e n
      exact atY e n
    by_cases oj : j = x ∨ j = y
    · rcases oj with rfl|rfl
      · exact (atX e.symm (fun b => n b.symm)).symm
      exact (atY e.symm (fun b => n b.symm)).symm
    rw [off oi,off oj]
    refine d _ _ ((on_track e).mpr ⟨s.nonzero oi e,fun c => ?_⟩)
    apply n
    refine link oi e c ?_ ?_
    · rintro rfl
      exact oj (.inl (s.distinct g ux e xu.symm (c.trans left.symm)))
    rintro rfl
    exact oj (.inr (s.distinct g vy e yv.symm (c.trans right.symm)))
  have sub : Finset.univ.filter (Free M) ⊆ ({u,v} : Finset V) := by
    intro i h
    have l := (Finset.mem_filter.mp h).2
    by_cases o : i = x ∨ i = y
    · rcases o with rfl|rfl
      · exact (l _ ((ht t).mpr rfl)).elim
      exact (l _ ((hw w).mpr rfl)).elim
    obtain ⟨j,e,c⟩ := s.hit g o
    by_contra n
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at n
    exact l _ (link o e c n.1 n.2)
  apply Finset.Subset.antisymm sub
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j e => ?_⟩
  rcases Finset.mem_insert.mp hi with a|b
  · exact e.2.2.1.1 a
  exact e.2.2.1.2 (Finset.mem_singleton.mp b)

end
end FourColor.Augment.Local
