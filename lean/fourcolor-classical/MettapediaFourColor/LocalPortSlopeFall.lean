import MettapediaFourColor.LocalPortSlopeCollapse

/-!
# Seven forced returns when the second hexagon does not grow
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

variable {b : Measure 8}

abbrev OrPattern (w : Rim) (i : Fin 8) (v : Rim) := fill w ∨ Looks i w v

abbrev OrEither (w : Rim) (i : Fin 8) (v : Rim) (j : Fin 8) (u : Rim) :=
  OrPattern w i v ∨ Looks j w u

local instance (w : Rim) (i : Fin 8) (v : Rim) : Decidable (OrPattern w i v) := by
  unfold OrPattern Looks
  infer_instance

local instance (w : Rim) (i : Fin 8) (v : Rim) (j : Fin 8) (u : Rim) :
    Decidable (OrEither w i v j u) := by
  unfold OrEither Looks
  infer_instance

private theorem dropOne {v : Rim} (i) (colors : Uniform b) (avoid : Avoid b)
    (miss : Missing b v) :
    ∀ w, 0 < b.mass w → ¬OrPattern w i v := by
  rintro w pos (h|h)
  · exact avoid _ pos h
  exact miss.avoid colors h pos

private theorem dropTwo {v u : Rim} (i j) (colors : Uniform b) (avoid : Avoid b)
    (miss : Missing b v) (next : Missing b u) :
    ∀ w, 0 < b.mass w → ¬OrEither w i v j u := by
  rintro w pos (h|h)
  · exact dropOne i colors avoid miss w pos h
  exact next.avoid colors h pos

private theorem fall0 (colors : Uniform b) (avoid : Avoid b)
    (h : Missing b ![0, A, 0, B, A, B, A, C]) :
    Missing b ![0, A, 0, B, A, C, A, C] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := A) (i := 2)
    (dropOne 3 colors avoid h) (by decide) (by decide +kernel) ?_)
  decide +kernel

private theorem fall1 (colors : Uniform b) (avoid : Avoid b)
    (h : Missing b ![0, A, B, C, A, B, 0, B]) :
    Missing b ![0, A, B, C, A, B, A, B] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := A) (i := 1)
    (dropOne 2 colors avoid h) (by decide) (by decide +kernel) ?_)
  decide +kernel

private theorem fall2 (colors : Uniform b) (avoid : Avoid b)
    (h : Missing b ![0, A, B, C, A, B, A, B]) :
    Missing b ![0, A, B, 0, A, B, A, B] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := C) (i := 0)
    (dropOne 2 colors avoid h) (by decide) (by decide +kernel) ?_)
  decide +kernel

private theorem fall3 (colors : Uniform b) (avoid : Avoid b)
    (h : Missing b ![0, A, B, 0, A, B, A, B]) (g : Missing b ![0, A, B, A, 0, B, 0, C]) :
    Missing b ![0, A, B, 0, A, B, A, C] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := A) (i := 1)
    (dropTwo 2 2 colors avoid h g) (by decide) (by decide +kernel) ?_)
  decide +kernel

private theorem fall4 (colors : Uniform b) (avoid : Avoid b)
    (h : Missing b ![0, A, B, 0, A, B, A, C]) :
    Missing b ![0, A, B, 0, B, A, B, C] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := C) (i := 0)
    (dropOne 2 colors avoid h) (by decide) (by decide +kernel) ?_)
  decide +kernel

private theorem fall5 (colors : Uniform b) (avoid : Avoid b)
    (h : Missing b ![0, A, B, 0, B, A, B, C]) :
    Missing b ![0, A, 0, B, 0, A, B, C] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := B) (i := 0)
    (dropOne 2 colors avoid h) (by decide) (by decide +kernel) ?_)
  decide +kernel

private theorem fall6 (colors : Uniform b) (avoid : Avoid b)
    (h : Missing b ![0, A, 0, B, A, C, A, C]) (g : Missing b ![0, A, B, 0, C, A, C, A]) :
    Missing b ![0, A, B, 0, A, C, A, C] := by
  refine Nat.eq_zero_of_not_pos (forbid (a := B) (i := 0)
    (dropTwo 3 2 colors avoid h g) (by decide) (by decide +kernel) ?_)
  decide +kernel

theorem cascade (colors : Uniform b) (avoid : Avoid b)
    (u : Missing b ![0, A, 0, B, A, B, A, C]) (v : Missing b ![0, A, B, 0, C, A, C, A])
    (s : Missing b ![0, A, B, A, 0, A, B, C]) (t : Missing b ![0, A, B, A, 0, B, 0, C])
    (k : Missing b ![0, A, B, C, A, B, 0, B]) :
    Missing b ![0, A, 0, A, 0, A, B, C] ∧ Missing b ![0, A, 0, B, 0, A, B, C] ∧
    Missing b ![0, A, 0, B, A, C, A, C] ∧ Missing b ![0, A, B, 0, A, C, A, C] ∧
    Missing b ![0, A, B, A, 0, A, B, C] := by
  have a := fall0 colors avoid u
  have d := fall2 colors avoid (fall1 colors avoid k)
  have f := fall4 colors avoid (fall3 colors avoid d t)
  exact ⟨(collapse colors avoid).2.1, fall5 colors avoid f, a, fall6 colors avoid a v, s⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
