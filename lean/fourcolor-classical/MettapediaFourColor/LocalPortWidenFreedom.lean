import MettapediaFourColor.LocalPortWidenColour

/-!
# Exactly which fine choices can be lost when reading the original vertices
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

variable (A : Spread H K)

theorem offered (z : Fin 6 → W) (u : Bits) :
    Binary.Offer K (A.keep ∘ z) (A.send X) u ↔ Binary.Offer H z X u := by
  refine ⟨fun ⟨_,f,h⟩ => ⟨_,A.restrict f,h⟩,
    fun ⟨Y,f,h⟩ => ⟨_,A.carries f,?_⟩⟩
  rw [← Function.comp_assoc,show A.send Y ∘ A.keep = Y from funext (A.back Y),h]

theorem tight (z : Fin 6 → W) :
    Binary.Tight K (A.keep ∘ z) (A.send X) ↔ Binary.Tight H z X := by
  constructor
  · intro h Y f
    have d := h _ (A.carries f)
    rwa [show Binary.pair (A.send X) (A.send Y) ∘ A.keep ∘ z = Binary.pair X Y ∘ z
      from funext fun i => Prod.ext (A.back X (z i)) (A.back Y (z i))] at d
  intro h B f
  have d := h _ (A.restrict f)
  rwa [show Binary.pair (A.send X) B ∘ A.keep ∘ z = Binary.pair X (B ∘ A.keep) ∘ z
    from funext fun i => Prod.ext (A.back X (z i)) rfl]

/-- Every monochromatic component of the specified binary layer
contains an old vertex. -/
def Anchored (X : W → F2) :=
  ∀ v, ∃ i, (graph K (A.send X)).Reachable v (A.keep i)

theorem unique (anchor : A.Anchored X) {B C : V → F2}
    (b : Binary.Fits K (A.send X) B) (c : Binary.Fits K (A.send X) C)
    (same : B ∘ A.keep = C ∘ A.keep) : B = C := by
  have transfer {s t} (path : (graph K (A.send X)).Reachable s t)
      (left : B s = C s) : B t = C t := by
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact left
    | tail _ e ih =>
      exact (show ∀ x y v w : F2, x ≠ y → v ≠ w → x=v → y=w by decide +kernel)
        _ _ _ _ (b e.1 e.2) (c e.1 e.2) ih
  funext v
  obtain ⟨i,path⟩ := anchor v
  exact transfer path.symm (congrFun same i)

theorem recovered (anchor : A.Anchored X) {B : V → F2}
    (b : Binary.Fits K (A.send X) B) : A.send (B ∘ A.keep) = B :=
  A.unique anchor (A.carries (A.restrict b)) b (funext (A.back _))

theorem free (f : Binary.Fits H X Y) (missing : ¬ A.Anchored X) :
    ∃ B, Binary.Fits K (A.send X) B ∧ B ∘ A.keep = Y ∧ B ≠ A.send Y := by
  classical
  unfold Anchored at missing
  push Not at missing
  obtain ⟨v,h⟩ := missing
  let d : V → F2 := fun w => if (graph K (A.send X)).Reachable v w then 1 else 0
  refine ⟨A.send Y + d, ?_, ?_, ?_⟩
  · intro s t e eq
    have g : (graph K (A.send X)).Adj s t := ⟨e,eq⟩
    have same : (graph K (A.send X)).Reachable v s ↔ (graph K (A.send X)).Reachable v t :=
      ⟨fun a => a.trans g.reachable,fun a => a.trans g.symm.reachable⟩
    simp only [Pi.add_apply, d, same, ne_eq, add_left_inj]
    exact A.carries f e eq
  · funext i
    simp [A.back,d,h]
  · intro e
    simpa [d,Reachable.refl] using congrFun e v

theorem anchored_iff (f : Binary.Fits H X Y) :
    A.Anchored X ↔ ∀ B, Binary.Fits K (A.send X) B → A.send (B ∘ A.keep) = B := by
  refine ⟨fun a _ b => A.recovered a b,fun h => ?_⟩
  by_contra e
  obtain ⟨B,g,b,t⟩ := A.free f e
  exact t (by rw [← b]; exact (h B g).symm)

end Spread

end
end FourColor.Augment.Local.Port.Vertex.Widen
