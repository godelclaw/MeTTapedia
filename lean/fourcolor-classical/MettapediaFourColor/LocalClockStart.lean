import MettapediaFourColor.LocalClock

/-! Spherical integration initializes the two registers of the clock. -/
namespace FourColor.Augment.Local.Clock
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : V → V → V} {i j k l m x y : V}
  {d : V → V → Ink} {f : Sym2 V → Ink}

theorem centre_constant (p : Rim G R i j k l m) (t : Sides G R f d)
    (h : hub i j k l m x y) : d x y = d l m := by
  have a := t.glue p.ij.symm
  have b := t.glue p.jk.symm
  have c := t.glue p.kl.symm
  have e := t.glue p.lm.symm
  rw [p.rj] at a
  rw [p.rk] at b
  rw [p.rl] at c
  rw [p.rm] at e
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (D : Data G) (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
theorem start (g : Geometry G) (p : Rim G (around D) i j k l m)
    (s : Single G l m f) (nt : ¬TaitColorable G) :
    ∃ d, Paint G (around D) i j k l m d := by
  obtain ⟨w,a,z⟩ := s.equalize g nt
  obtain ⟨d,t⟩ := sides_of_single D sphere g z.toSingle
  have r := around_rho D sphere g
  have h := p.read g r z
  let b := w s(j,k)
  let c := w s(i,j)
  let enc := fun u => (bit b u,bit c u)
  have bc : b ≠ c := (on_track p.ij).mp h.mid |>.2.symm
  have nz : c ≠ 0 := ((on_track p.ij).mp h.mid).1
  have ac : c ≠ a := by
    have e := h.middle
    rw [p.step.spoke g r (show Boundary G w 0 from z.sum),Sym2.eq_swap (a := j)] at e
    intro bad
    change c+b = a at e
    exact h.nonzero (add_left_cancel (e.trans (bad ▸ (add_zero c).symm)))
  have inj : Function.Injective enc := by
    exact (show ∀ b c : Ink, b ≠ 0 → c ≠ 0 → b ≠ c →
      ∀ u v : Ink, (bit b u,bit c u) = (bit b v,bit c v) → u = v
      by decide +kernel) b c h.nonzero nz bc
  have ext (x y : V) (e : G.Adj x y) (u : hub i j k l m x y) :
      d y x + d l m = w s(x,y) := by
    rw [← centre_constant p t u,add_comm,t.edge e]
  have aa : enc a = (1,1) := by simp [enc,bit,z.live,h.ne.symm,ac.symm,b,c]
  refine ⟨fun x y => enc (d x y + d l m),fun _ _ h => by rw [t.glue h],
    fun _ _ h => ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [centre_constant p t h,ink_twice]; rfl
  · rw [ext _ _ p.lm (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))),(z.zero _ _ p.lm).mpr rfl]
    rfl
  · rw [ext _ _ p.mi (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))),
      z.right _ p.mi (p.step.step.step.ik r).symm,aa]
  · rw [ext _ _ p.ij (.inl ⟨rfl,rfl⟩)]
    change enc c = _
    simp [enc,bit,nz,bc.symm]
  · rw [ext _ _ p.jk (.inr (.inl ⟨rfl,rfl⟩))]
    change enc b = _
    simp [enc,bit,show b ≠ 0 from h.nonzero,bc]
  · rw [ext _ _ p.kl (.inr (.inr (.inl ⟨rfl,rfl⟩))),
      Sym2.eq_swap (a := k),z.left _ p.kl.symm (p.step.step.ik r),aa]
  intro x y e u
  exact (z.zero _ _ e).mp ((t.edge e).symm.trans ((ink_zero _ _).mpr
    (add_right_cancel (inj u))))

end
end FourColor.Augment.Local.Clock
