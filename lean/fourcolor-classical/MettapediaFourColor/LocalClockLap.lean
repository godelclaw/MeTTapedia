import MettapediaFourColor.LocalClockReturn

/-! One circuit of the pentagon transposes the remaining two colours
at the other end of the spoke. In particular no odd number of circuits
can return the entire disk. -/
namespace FourColor.Augment.Local.Clock
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : V → V → V} {i j k l m x y : V}
  {d : V → V → Ink}

def lap (G : SimpleGraph V) (R : V → V → V) (i j k l m : V) :=
  travel G R 5 i j k l m

theorem finite_five (l : List Bool) (n : l.length = 5)
    (a : run l 0 = (0, 1)) (b : run l 3 = (3, 4)) (x : ℕ) (u : x < 4)
    (v : x ≠ 0) (w : x ≠ 3) : (run l x).1 + x = 3 := by
  obtain ⟨i,j,k,u',v',rfl⟩ : ∃ i j k u v, l = [i,j,k,u,v] := by
    match l with
    | [a,b,c,d,e] => exact ⟨_,_,_,_,_,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ =>
      simp at n
  exact (show ∀ i j k u v : Bool, run [i,j,k,u,v] 0 = (0,1) →
    run [i,j,k,u,v] 3 = (3,4) → ∀ t : Fin 4, t.val ≠ 0 → t.val ≠ 3 →
      (run [i,j,k,u,v] t.val).1 + t.val = 3 by decide +kernel)
        i j k u' v' a b ⟨x,u⟩ v w

def probe (R : V → V → V) (m i : V) (d : V → V → Ink) :=
  number (d (R m i) (back R (R m i) m))

variable [Fintype V] [DecidableRel G.Adj]

theorem remote (g : Geometry G) (r : Rho G R) (p : Rim G R i j k l m) :
    beyond i j k l m (R m i) := by
  have v := r.near p.mi
  exact ⟨r.away p.mi,fun h => g.triangle p.mi p.ij (h ▸ v.symm),
    fun h => g.triangle p.kl p.lm (h ▸ v), (r.corner g p.lm.symm p.rm).1,v.ne.symm⟩

theorem shoulder (g : Geometry G) (r : Rho G R) (p : Rim G R i j k l m)
    (h : Paint G R i j k l m d) :
    d (R m i) m = 0 ∧ d (R m i) (R (R m i) m) = (1,1) := by
  have e := (r.corner g p.lm.symm p.rm).2
  rw [h.glue (r.near p.mi).symm,← h.glue (r.near p.mi),e,h.gap,h.glue p.mi,h.mi]
  exact ⟨rfl,rfl⟩

variable [DecidableEq V] (D : Data G)
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
theorem lap_paint (g : Geometry G) (nt : ¬TaitColorable G)
    (p : Rim G (around D) i j k l m) (b : Paint G (around D) i j k l m d) :
    Paint G (around D) i j k l m (lap G (around D) i j k l m d) := by
  have b₁ := turn D sphere g p b nt
  have b₂ := turn D sphere g p.step.step.step b₁ nt
  have b₃ := turn D sphere g p.step b₂ nt
  have b₄ := turn D sphere g p.step.step.step.step b₃ nt
  exact turn D sphere g p.step.step b₄ nt

include sphere in
theorem alternate (g : Geometry G) (nt : ¬TaitColorable G)
    (p : Rim G (around D) i j k l m) (b : Paint G (around D) i j k l m d) :
    probe (around D) m i (lap G (around D) i j k l m d) + probe (around D) m i d = 3 := by
  let R := around D
  let x := R m i
  have r : Rho G R := around_rho D sphere g
  have e : G.Adj x m := (r.near p.mi).symm
  have f := r.near e
  have h : G.Adj x (back R x m) := r.near f
  have z := remote g r p
  have a := shoulder g r p b
  have a' := shoulder g r p (lap_paint D sphere g nt p b)
  obtain ⟨l',len,q⟩ := tape D sphere g nt p b z 5
  have gl := fun {y v} (h : G.Adj y v) => record_glue D sphere g nt p b 5 h
  let w := record G R 5 i j k l m d
  have u := (rim_read D sphere g nt p b 5).1
  change (w m l,w i m,w j i,w k j,w l k) = (1,4,16,2,8) at u
  simp only [Prod.mk.injEq] at u
  have g₁ : w x m = 1 := by
    have d := gl e.symm
    change w m (R m (R m i)) = w x m at d
    rwa [(r.corner g p.lm.symm p.rm).2,u.1,eq_comm] at d
  have g₂ : w x (R x m) = 4 := (gl e).trans ((gl p.mi).trans u.2.1)
  have f₁ := q _ e
  have f₂ := q _ f
  change run l' (number (d x m)) = (number (lap G R i j k l m d x m),w x m) at f₁
  change run l' (number (d x (R x m))) =
    (number (lap G R i j k l m d x (R x m)),w x (R x m)) at f₂
  unfold x at f₁ f₂
  rw [a.1,a'.1,g₁] at f₁
  rw [a.2,a'.2,g₂] at f₂
  have diff (y : V) (c : G.Adj x y) : number (d x y) ≠ number (d x (R x y)) := by
    intro eq
    have t := number_inj _ _ eq
    rw [show d x (R x y) = d y x from b.glue c] at t
    rcases Sym2.eq_iff.mp (b.sound c t) with d|d
    · exact z.2.2.2.1 d.1
    exact z.2.2.2.2 d.1
  have neq₀ := diff _ h
  rw [(r.three g e).2.2,show d x m = 0 from a.1] at neq₀
  have neq₃ := diff _ f
  rw [show d x (R x m) = (1,1) from a.2] at neq₃
  have t := finite_five l' len f₁ f₂ _ (number_small _) neq₀ neq₃.symm
  rw [q _ h] at t
  exact t

end
end FourColor.Augment.Local.Clock
