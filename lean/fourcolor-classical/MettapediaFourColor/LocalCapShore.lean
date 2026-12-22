import MettapediaFourColor.LocalCapExchange

/-!
# Detecting the protected side from the matching alone

Each vertex of the first cycle sends its matching edge to the second.
The first cycle separates the sphere. At each of its vertices just
one sector faces away from the second cycle. That sector is transported
along the first cycle, so it has the same value in every face labelling.
Apply this to the wall of the second matching.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H : SimpleGraph V} {x y u v i j : V} {R : V → V → V}
  {d w : V → V → Ink}

def AllSpokes (G F : SimpleGraph V) (x y : V) :=
  ∀ i j, (G \ F).Reachable x i → F.Adj i j → (G \ F).Reachable y j

variable [Fintype V] [DecidableRel G.Adj]

theorem off_side (g : Geometry G) (r : Rho G R) (h : Full G F)
    (s : Sides G R (wall G F x) d) (leg : G.Adj x y)
    (n : ¬(G \ F).Reachable x y) (walk : (G \ F).Reachable y u) (e : G.Adj u v) :
    d u v = d x y := by
  have free (t : V) : ∃ z, (G \ F).Adj t z := by
    obtain ⟨m,a⟩ := h.hit t
    obtain ⟨k,_,b,_,ne,_,_⟩ := arms g (h.sub a)
    exact ⟨k,b,fun f => ne (h.unique a f)⟩
  obtain ⟨m,a⟩ := free y
  obtain ⟨l,b⟩ := free u
  have nu : ¬(G \ F).Reachable x u := fun z => n (z.trans walk.symm)
  have carry := (wall_circuit g h x).carry g r s sdiff_le n a walk b
  have back : d y x = d x y := by rw [← ink_zero,s.edge leg.symm,wall_quiet n]
  exact ((turn g r s e b.1 (wall_quiet nu)).trans carry.symm).trans
    ((turn g r s a.1 leg.symm (wall_quiet n)).trans back)

/-- Two of the three sectors have the exterior value. -/
theorem corner_unique (g : Geometry G) (r : Rho G R)
    (s : Sides G R (wall G F x) d) (a : AllSpokes G F x y)
    (p : Partner G F H x y) (n : ¬(G \ F).Reachable x y)
    (re : (G \ F).Reachable x u) (h : G.Adj u i) (k : G.Adj u j)
    (hi : d u i ≠ d x y) (hj : d u j ≠ d x y) : i = j := by
  obtain ⟨m,f⟩ := p.first.hit u
  have e := p.first.sub f
  have z := off_side g r p.first s p.edge n (a u m re f) e.symm
  have d0 : d u m = d x y := by
    refine Eq.trans ?_ z
    rw [← ink_zero,s.edge e,wall_val e,ite_eq_left re,inkOff,ite_eq_left
      (show s(u,m) ∈ F.edgeSet from f)]
  have d1 := (s.glue e).trans z
  have ne := r.away e
  have d2 := r.three g e
  have options := list_three g e (r.near e) (r.near (r.near e)) ne.symm d2.1.symm d2.2.1.symm
  have pick (v : V) (l : G.Adj u v) (q : d u v ≠ d x y) : v = back R u m := by
    rcases options v l with rfl|rfl|t
    · exact (q d0).elim
    · exact (q d1).elim
    exact t
  exact (pick _ h hi).trans (pick _ k hj).symm

theorem corner_start (g : Geometry G) (r : Rho G R)
    (s : Sides G R (wall G F x) d) (h : Full G F) (e : F.Adj x y) :
    d x (back R x y) ≠ d x y := by
  have l := h.sub e
  have off : (G \ F).Adj x (R x y) :=
    ⟨r.near l,fun f => r.away l (h.unique f e)⟩
  have eq : d x (R x y) = d x y := by
    rw [s.glue l,← ink_zero,s.edge l.symm,wall_val l.symm]
    simp [inkOff,e.symm]
  intro bad
  apply (wall_circuit g h x).signal _ off
  rw [← s.edge off.1,ink_zero,← s.glue off.1]
  exact eq.trans bad.symm

theorem corners (g : Geometry G) (r : Rho G R)
    (s : Sides G R (wall G F x) d) (t : Sides G R (wall G H x) w)
    (a : AllSpokes G F x y) (p : Partner G F H x y)
    (n : ¬(G \ F).Reachable x y) (walk : (G \ F).Reachable x u) :
    ∃ i, G.Adj u i ∧ d u i ≠ d x y ∧ w u i ≠ w x y := by
  rw [reachable_iff_reflTransGen] at walk
  induction walk with
  | refl =>
    exact ⟨back R x y,r.near (r.near p.edge),corner_start g r s p.first p.mark.1,
      corner_start g r t p.second p.mark.2⟩
  | @tail v b path e ih =>
    obtain ⟨k,l,dk,wk⟩ := ih
    have reach := (reachable_iff_reflTransGen _ _).mpr path
    have transfer (i : V) (edge : G.Adj v i) (h : d v i ≠ d x y) : w v i ≠ w x y :=
      (corner_unique g r s a p n reach l edge dk h) ▸ wk
    by_cases q : d b v = d x y
    · have h : d v b ≠ d x y := by
        intro z
        have jump : wall G F x s(v,b) ≠ 0 := by
          rw [wall_val e.1,ite_eq_left reach,inkOff,ite_eq_right
            (show s(v,b) ∉ F.edgeSet from e.2)]
          decide +kernel
        exact jump ((s.edge e.1).symm.trans ((ink_zero _ _).mpr (z.trans q.symm)))
      refine ⟨_,r.near e.1.symm,?_,?_⟩
      · rw [s.glue e.1.symm]; exact h
      rw [t.glue e.1.symm]; exact transfer _ e.1 h
    refine ⟨_,e.1.symm,q,?_⟩
    rw [← t.glue e.1]
    exact transfer _ (r.near e.1) (by rw [s.glue e.1]; exact q)

theorem AllSpokes.avoid [DecidableEq V] {D : Data G}
    (a : AllSpokes G F x y) (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
    (g : Geometry G) (p : Partner G F H x y) (n : ¬(G \ F).Reachable x y)
    (m : ¬(G \ H).Reachable x y) :
    ∀ i, (G \ F).Reachable x i → ¬(G \ H).Reachable y i := by
  obtain ⟨_,s⟩ := (wall_circuit g p.first x).potential D sphere g
  obtain ⟨_,t⟩ := (wall_circuit g p.second x).potential D sphere g
  have r := around_rho D sphere g
  intro i e h
  obtain ⟨j,l,_,q⟩ := corners g r s t a p n e
  exact q (off_side g r p.second t p.edge m h l)

end
end FourColor.Augment.Local.Cap
