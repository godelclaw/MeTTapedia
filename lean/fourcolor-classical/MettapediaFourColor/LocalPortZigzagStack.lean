import MettapediaFourColor.LocalPortZigzagAdvance

/-!
# Reconstruction on a stack of any length
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} {G : SimpleGraph V} {k n : ℕ} {C D : Frame G (Fin k)}
  {w : Rails.Word (Fin k)}

structure Last (C : Frame G (Fin k)) extends Hoop G k where
  enter : ∀ i, out i = C.src i ∧ atV i = C.dst i
  all : ∀ x, C.side x ∨ ∃ i, atV i = x

/-- Only geometric data. Each step adds the two rows of one cycle. -/
inductive Stack : Frame G (Fin k) → ℕ → Prop
  | last {C : Frame G (Fin k)} (h : Last C) : Stack C 1
  | step {n : ℕ} {C D : Frame G (Fin k)} (h : Extend C D) (p : Stack D n) : Stack C (n+1)

variable [Fintype V] [DecidableRel G.Adj]

theorem Extend.supply (h : Extend C D) (g : Geometry G)
    (s : Supplies C w) {u : Fin k → Colour}
    (pass : Row (readBank w true) (List.ofFn u)) :
    Supplies D (banks u (fun i => w (false,i))) := by
  obtain ⟨f,m,z⟩ := s
  obtain ⟨t,keep,r,b⟩ := h.prime z u
  obtain ⟨v,out,inn⟩ := h.toHoop.fill g b pass
  have good (x) (l : D.side x) : sound G v x := by
    rcases (h.growth x).mp l with a|⟨i,rfl⟩
    · refine m.preserve a (fun i e j => ?_)
      rw [out i (fun q eq => h.beyond q (eq ▸ e)),keep _ e]
    exact inn i
  refine ⟨v,⟨fun i e => (good i e).1,fun i e => (good i e).2⟩,?_⟩
  intro i
  have ext' (j) : D.dst i ≠ h.atV j :=
    fun e => D.far i ((h.growth _).mpr (.inr ⟨j,e.symm⟩))
  exact (congrArg v (Sym2.eq_swap ..)).trans
    ((out _ ext' _).trans ((congrArg t (Sym2.eq_swap ..)).trans (r i)))

theorem Last.colour (h : Last C) (g : Geometry G) (s : Supplies C w)
    (pass : Row (readBank w true) (readBank w false)) :
    TaitColorable G := by
  classical
  obtain ⟨f,m,z⟩ := s
  have spokes (i) : f s(h.out i,h.atV i) = shade (w i) := by
    rw [(h.enter i).1,(h.enter i).2,z]
  obtain ⟨v,out,inn⟩ := h.toHoop.fill g spokes pass
  have good (x) : sound G v x := by
    rcases h.all x with a|⟨i,rfl⟩
    · exact m.preserve a (fun i e => out i fun j k => C.far j (by
        rw [← (h.enter j).2,← k]; exact e))
    exact inn i
  have flow : Boundary G v 0 := fun x => (good x).2
  apply (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three (G := G)
    (fun x => (SimpleGraph.degree_instance_independent x _ _).trans (g.incidentDegree x))).mpr
  refine ⟨_,graph_boundary g flow,?_⟩
  rintro ⟨⟨x,y⟩,e⟩
  exact (good x).1 _ e

end Zigzag

end
end FourColor.Augment.Local.Port.Height
