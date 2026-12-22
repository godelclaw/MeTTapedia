import MettapediaFourColor.LocalCapSides

/-!
# A complementary cycle separates the two incident faces

Fix an edge xr off the perfect matching H. Give just its component
in G ∖ H a nonzero colour. Its two face labels across xr differ.
Every vertex in any other component sees a single label, constant
along that component. So that component cannot touch both faces.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G H F : SimpleGraph V} {x y r j k u v : V}

def wall (G H : SimpleGraph V) (x : V) : Sym2 V → Ink :=
  Sym2.lift ⟨fun i j => if (G \ H).Reachable x i ∧ (G \ H).Reachable x j then
    inkOff H (0,1) s(i,j) else 0,by
    intro i j
    simp only [and_comm,Sym2.eq_swap]⟩

theorem wall_val (e : G.Adj u v) :
    wall G H x s(u,v) =
    if (G \ H).Reachable x u then inkOff H (0,1) s(u,v) else 0 := by
  simp only [wall,Sym2.lift_mk,inkOff,mem_edgeSet]
  by_cases a : (G \ H).Reachable x u
  · by_cases h : H.Adj u v
    · simp [h]
    have b := a.trans (show (G \ H).Adj u v from ⟨e,h⟩).reachable
    simp [a,b]
  simp [a]

theorem wall_quiet (n : ¬(G \ H).Reachable x u) (v : V) : wall G H x s(u,v) = 0 := by
  simp [wall,n]

variable [Fintype V] [DecidableRel G.Adj]

theorem wall_circuit (g : Geometry G) (h : Full G H) (x : V) :
    Circuit G (G \ H) x (wall G H x) := by
  refine ⟨?_,?_,fun u v n _ => wall_quiet n v,fun u _ _ n _ _ _ => wall_quiet n⟩
  · intro i j k l a b c jk jl kl
    rw [wall_val a,wall_val b,wall_val c]
    split
    · exact h.off g (0,1) _ _ _ _ a b c jk jl kl
    simp
  intro v e
  rw [wall_val e.1,ite_eq_left (.refl _),inkOff,ite_eq_right (show s(x,v) ∉ H.edgeSet from e.2)]
  decide +kernel

variable [DecidableEq V] {D : Data G}

def onSide (D : Data G) (d : G.Dart) (u : V) : Prop :=
  ∃ v, ∃ e : G.Adj u v, dartOrbitFace D.toRotationSystem ⟨(u,v),e⟩ =
    dartOrbitFace D.toRotationSystem d

/-- A component distinct from that of the edge cannot visit both its faces. -/
theorem one_side (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
    (g : Geometry G) (h : Full G H) (e : (G \ H).Adj x r)
    (left : onSide D ⟨(x, r), e.1⟩ u) (right : onSide D ⟨(r, x), e.1.symm⟩ y)
    (n : ¬(G \ H).Reachable x y) : ¬(G \ H).Reachable y u := by
  intro path
  have a := wall_circuit g h x
  obtain ⟨p,s⟩ := a.potential D sphere g
  have rho := around_rho D sphere g
  obtain ⟨v,b,j⟩ := left
  obtain ⟨w,c,k⟩ := right
  have free (t : V) : ∃ z, (G \ H).Adj t z := by
    obtain ⟨m,e⟩ := h.hit t
    obtain ⟨i,_,a,_,n,_,_⟩ := arms g (h.sub e)
    exact ⟨i,a,fun f => n (h.unique e f)⟩
  obtain ⟨m,hm⟩ := free y
  obtain ⟨l,hl⟩ := free u
  have nu : ¬(G \ H).Reachable x u := fun z => n (z.trans path.symm)
  have carry := a.carry g rho s sdiff_le n hm path hl
  have eq := ((turn g rho s c hm.1 (wall_quiet n)).trans carry).trans
    (turn g rho s hl.1 b (wall_quiet nu))
  rw [side_val D _ c,side_val D _ b,j,k] at eq
  apply a.signal _ e
  rw [← s.edge e.1,ink_zero,side_val D _ e.1,side_val D _ e.1.symm]
  exact eq.symm

end
end FourColor.Augment.Local.Cap
