import MettapediaFourColor.LocalPortWidenPaths

/-!
# Exact restriction of binary components and all their choices
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {V U : Type} {K : SimpleGraph V} {J : SimpleGraph U}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Spread

variable (A : Spread H K) {i j : W}

theorem keep_injective : Function.Injective A.keep := by
  classical
  intro i j h
  have t := A.back (fun v => if v = i then 1 else 0) j
  rw [← h,A.back] at t
  by_contra d
  simp [Ne.symm d] at t

theorem equal {s t : V} (e : K.Adj s t) :
    ∃ i j, H.Adj i j ∧ ∀ X, A.send X s = A.send X t ↔ X i = X j := by
  obtain ⟨i,j,h,b⟩ := A.edge e
  exact ⟨i,j,h,fun X => (show ∀ x y v w : F2, x+y = v+w → (x=y ↔ v=w) by
    decide +kernel) _ _ _ _ (b X)⟩

theorem carries (f : Binary.Fits H X Y) : Binary.Fits K (A.send X) (A.send Y) := by
  intro s t e u v
  obtain ⟨_,_,h,b⟩ := A.equal e
  exact f h ((b X).mp u) ((b Y).mp v)

/-- The second label at the fine scale is arbitrary. It need not
come from a chosen field on the old graph. -/
theorem restrict {B : V → F2} (f : Binary.Fits K (A.send X) B) :
    Binary.Fits H X (B ∘ A.keep) := by
  intro i j e p
  apply (A.walk e).cross (Z := B)
  intro s t h g
  apply f h
  exact (show ∀ x y v w : F2, x+y = v+w → v=w → x=y by decide +kernel)
    _ _ _ _ (g X) p

theorem fits : Binary.Fits K (A.send X) (A.send Y) ↔ Binary.Fits H X Y := by
  refine ⟨fun f => ?_, A.carries⟩
  have e := A.restrict f
  rwa [show A.send Y ∘ A.keep = Y from funext (A.back Y)] at e

theorem push (path : (graph H X).Reachable i j) :
    (graph K (A.send X)).Reachable (A.keep i) (A.keep j) := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact Reachable.refl _
  | tail _ e ih =>
    refine ih.trans ((A.walk e.1).reach fun _ _ _ g => ?_)
    exact (show ∀ x y v w : F2, x+y = v+w → v=w → x=y by decide +kernel)
      _ _ _ _ (g X) e.2

/-- An old component is detected by its own binary indicator. Its
image stays constant along every new edge of the selected layer. -/
theorem connected :
    (graph K (A.send X)).Reachable (A.keep i) (A.keep j) ↔ (graph H X).Reachable i j := by
  classical
  refine ⟨fun path => ?_,A.push⟩
  let Y : W → F2 := fun w => if (graph H X).Reachable i w then 1 else 0
  have stable {s t : V} (e : (graph K (A.send X)).Adj s t) : A.send Y s = A.send Y t := by
    obtain ⟨u,v,h,b⟩ := A.equal e.1
    have d : (graph H X).Adj u v := ⟨h,(b X).mp e.2⟩
    have g : (graph H X).Reachable i u ↔ (graph H X).Reachable i v :=
      ⟨fun c => c.trans d.reachable,fun c => c.trans d.symm.reachable⟩
    exact (b Y).mpr (by simp only [Y,g])
  have same {s t : V} (p : (graph K (A.send X)).Reachable s t) : A.send Y s = A.send Y t := by
    rw [reachable_iff_reflTransGen] at p
    induction p with
    | refl => rfl
    | tail _ e ih => exact ih.trans (stable e)
  have f := same path
  rw [A.back,A.back] at f
  simpa [Y,Reachable.refl] using f

theorem sides {k : ℕ} [NeZero k] {z : Fin k → W} {l r : Fin k} :
    Trail.Sides K (A.keep ∘ z) (A.send X) l r ↔ Trail.Sides H z X l r := by
  simp only [Trail.Sides, Function.comp_apply,A.back,A.connected]

end Spread

end
end FourColor.Augment.Local.Port.Vertex.Widen
