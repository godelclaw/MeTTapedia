import MettapediaFourColor.LocalPortTollShell

/-!
# Completing a rotation chart along a list of triangles
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Moment
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : Plate} {c : P.Cell} {z : P.Label → W} {s : List P.Cell}

/-- One row is forced by its first triangle. No vertex that was
already visible can be moved by this choice. -/
theorem Outline.extend (a : P.Outline R s z) (geo : WheelGeometricDomain.Data R)
    (ok : P.builds s c) : ∃ w, P.Outline R (c :: s) w ∧
      ∀ j, P.fixed s j → w j = z j := by
  let : NeZero (P.count c) := ⟨(P.positive c).ne'⟩
  have t := a.corner geo.triangular (ok.2.1 0 rfl)
  obtain ⟨r,row,zero⟩ := RimAt.around geo (a.size c) t.1
  let u := fun i : Fin (P.count c) => r (-i)
  have turn (i) : Corner R (z (P.base c)) (u i) (u (i + 1)) := by
    have e := row.order (-(i + 1))
    rw [show -(i + 1) + 1 = -i by abel] at e
    exact e
  have agree : ∀ i, P.fixed s (P.tip c i) → u i = z (P.tip c i) := by
    apply pinned (v := fun i => z (P.tip c i)) turn (fun i => P.fixed s (P.tip c i))
    · simpa only [u,neg_zero] using zero
    intro i hi f
    have g := ok.2.2 i hi
    rw [successor] at g
    exact ⟨given_start (g f),a.corner geo.triangular (g f)⟩
  let w := fun j => if e : P.AtCell c j then u e.choose else z j
  have eq (i) : w (P.tip c i) = u i := by
    have e : P.AtCell c (P.tip c i) := ⟨i,rfl⟩
    unfold w
    rw [dite_eq_left e,ok.1 _ _ e.choose_spec]
  have keep : ∀ j, P.fixed s j → w j = z j := by
    intro j h
    by_cases e : P.AtCell c j
    · obtain ⟨i,rfl⟩ := e
      exact (eq i).trans (agree i h)
    exact dite_eq_right e
  refine ⟨w,⟨fun d => ?_,fun d hd i => ?_⟩,keep⟩
  · rw [keep _ (.inl ⟨_,rfl⟩),a.size]
  rw [keep _ (.inl ⟨_,rfl⟩)]
  rcases List.mem_cons.mp hd with rfl|hs
  · rw [eq,eq,successor]
    exact turn i
  rw [keep _ (.inr ⟨d,hs,i,rfl⟩),keep _ (.inr ⟨d,hs,_,rfl⟩)]
  exact a.turn d hs i

theorem Outline.complete (geo : WheelGeometricDomain.Data R)
    (a : P.Outline R s z) {rest : List P.Cell} (cover : P.grows s rest = true) :
    ∃ w, P.Chart R w := by
  induction rest generalizing s z with
  | nil =>
    simp only [grows,List.all_eq_true,List.mem_finRange,decide_eq_true_eq,true_implies] at cover
    exact ⟨z,a.size,fun c => a.turn c (cover c)⟩
  | cons c rest ih =>
    simp only [grows,Bool.and_eq_true,decide_eq_true_eq] at cover
    obtain ⟨w,b,_⟩ := a.extend geo cover.1
    exact ih b cover.2

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
