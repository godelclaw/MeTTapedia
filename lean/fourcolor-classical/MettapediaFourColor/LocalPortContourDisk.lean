import MettapediaFourColor.LocalPortContourCharge

/-!
# Triangle consistency suffices on the actual exterior graph
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
namespace Contour
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} {S : V → Prop} {f : Sym2 V → Ink}

variable {W : Type} {H : SimpleGraph W}

def Flat (H : SimpleGraph W) (w : W → W → F2) :=
  ∀ x y z, H.Adj x y → H.Adj y z → H.Adj z x →
    w x y + (w y z + w z x) = 0

def Integrates (H : SimpleGraph W) :=
  ∀ w : W → W → F2, (∀ x y, w x y = w y x) → Flat H w →
    ∃ t : W → F2, ∀ ⦃x y⦄, H.Adj x y → t x + t y = w x y

variable (w : Face D → Face D → F2) (sym : ∀ x y, w x y = w y x)

def wire (sym : ∀ x y, w x y = w y x) : Sym2 V → Ink :=
  Sym2.lift ⟨fun x y => if h : G.Adj x y then
      (w (left D ⟨(x,y),h⟩) (left D ⟨(y,x),h.symm⟩),0) else 0,
    fun x y => by
      dsimp only
      by_cases h : G.Adj x y
      · rw [dite_eq_left h,dite_eq_left h.symm,sym]
      rw [dite_eq_right h,dite_eq_right (mt Adj.symm h)]⟩

theorem read (x y : V) (h : G.Adj x y) :
    wire w sym s(x,y) =
      (w (left D ⟨(x,y),h⟩) (left D ⟨(y,x),h.symm⟩),0) :=
  dite_eq_left h

variable (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
include sphere g

theorem outside_zero (flat : Flat (Outside D S) w) (x : V) (out : ¬ S x) :
    amount G (wire w sym) x = 0 := by
  let R := around D
  let a := fun x y (e : G.Adj x y) => left D ⟨(x,y),e⟩
  have r := around_rho D sphere g
  have glue (y) (e : G.Adj x y) : a x (R x y) (around_edge D e) = a y x e.symm := by
    unfold a R
    rw [← around_dart D e]
    exact dartOrbitFace_phi_eq D.toRotationSystem ⟨(y,x),e.symm⟩
  have near (y) (e : G.Adj x y) : (Outside D S).Adj (a x y e) (a y x e.symm) :=
    outside_link sphere (e := ⟨(x,y),e⟩) (fun h => out h.1)
  apply read_amount g
  intro i j k e f h ij ik jk
  have one (u v z : V) (xu : G.Adj x u) (xv : G.Adj x v) (xz : G.Adj x z)
      (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) (eq : R x u = v) :
      wire w sym s(x,u) + (wire w sym s(x,v) + wire w sym s(x,z)) = 0 := by
    obtain ⟨l,m⟩ := r.cycle xu xv xz uv uz vz eq
    have same {p q} (b : G.Adj x p) (c : G.Adj x q) (t : R x p = q) :
        a p x b.symm = a x q c := by subst q; exact (glue _ b).symm
    have s := same xu xv eq
    have t := same xv xz l
    have o := same xz xu m
    have n := near _ xu
    have p := near _ xv
    have q := near _ xz
    rw [s] at n
    rw [t] at p
    rw [o] at q
    rw [read _ _ _ _ xu,read _ _ _ _ xv,read _ _ _ _ xz]
    apply Prod.ext
    · change w (a x u xu) (a u x xu.symm) + (w (a x v xv) (a v x xv.symm) +
        w (a x z xz) (a z x xz.symm)) = 0
      rw [s,t,o]
      exact flat _ _ _ n p q
    change (0:F2) + (0 + 0) = 0
    simp
  rcases eq_or_ne (R x i) j with t|t
  · exact one _ _ _ e f h ij ik jk t
  have t' := ((list_three g e f h ij ik jk _ (r.near e)).resolve_left (r.away e)).resolve_left t
  rw [add_comm (wire w sym s(x,j))]
  exact one _ _ _ e h f ik ij jk.symm t'

theorem exterior (conn : Joined G S) : Integrates (Outside D S) := by
  intro v comm flat
  have closed : ∃ k, Boundary G k 0 ∧ ∀ x y,
      ¬ (S x ∧ S y) → k s(x,y) = wire v comm s(x,y) := by
    by_cases h : ∃ r, S r
    · obtain ⟨r,s⟩ := h
      refine cancel_inside g conn r s Finset.univ ?_
      intro x nz
      exact ⟨Classical.byContradiction fun m => nz (outside_zero v comm sphere g flat _ m),
        .inr (Finset.mem_univ _)⟩
    refine ⟨_,?_,fun _ _ _ => rfl⟩
    intro x i j k e f h' ij ik jk
    rw [← amount_at g e f h' ij ik jk]
    exact outside_zero v comm sphere g flat _ (fun m => h ⟨x,m⟩)
  obtain ⟨k,c,e⟩ := closed
  obtain ⟨p,hp⟩ := FaceCut.integrate D sphere g c
  refine ⟨fun z => (p z).1,?_⟩
  rintro _ _ ⟨_,d,off,rfl,rfl⟩
  have r := hp d
  rw [e _ _ off,read _ _ _ _ d.adj] at r
  exact congrArg Prod.fst r

end Contour
end
end FourColor.Augment.Local.Port.Dual
