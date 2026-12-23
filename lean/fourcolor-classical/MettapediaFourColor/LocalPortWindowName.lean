import MettapediaFourColor.LocalPortEight

/-!
# Naming an omitted colour without changing the Kempe class

The first two sites fix 0 and A. Name a colour missing on the chosen
window C. Each palette transposition is realized by a sequence of
whole components, including all interior components.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}

open Eight

theorem PlanarCuts.name_missing {W : Type} [Finite W] {H : SimpleGraph W}
    {z : Fin k → W} {p : W → Ink} (c : PlanarCuts H z) (ok : Vertex.Proper H p)
    {s : Fin 5 → Fin k} (first : s 0 = 0) (second : s 1 = 1) {x : Ink}
    (miss : ∀ i, (p ∘ z) (s i) ≠ x) :
    ∃ q, Vertex.Route H p q ∧ (q ∘ z) 0 = 0 ∧ (q ∘ z) 1 = A ∧
      ∀ i, (q ∘ z) (s i) ≠ C := by
  let e := Equiv.swap ((p ∘ z) 0) (0 : Ink)
  let r := e ∘ p
  have one : Vertex.Route H p r := swap_route ok _ _
  have pr := Vertex.route_proper ok one
  have zero : (r ∘ z) 0 = 0 := Equiv.swap_apply_left _ _
  have ne : (r ∘ z) 1 ≠ 0 := by
    have h := pr (c.rim 0)
    rw [zero_add] at h
    exact h.symm.trans_eq zero
  let l := Equiv.swap ((r ∘ z) 1) A
  let t := l ∘ r
  have two : Vertex.Route H r t := swap_route pr _ _
  have a : (t ∘ z) 0 = 0 := by
    change l ((r ∘ z) 0) = 0
    rw [zero]
    exact Equiv.swap_apply_of_ne_of_ne ne.symm (by decide)
  have b : (t ∘ z) 1 = A := Equiv.swap_apply_left _ _
  have off (i) : (t ∘ z) (s i) ≠ l (e x) := l.injective.ne (e.injective.ne (miss i))
  have da := off 0
  have db := off 1
  rw [first,a] at da
  rw [second,b] at db
  let y := Equiv.swap (l (e x)) C
  have three : Vertex.Route H t (y ∘ t) :=
    swap_route (Vertex.route_proper pr two) _ _
  refine ⟨_,(one.trans two).trans three,?_,?_,fun i => ?_⟩
  · change y ((t ∘ z) 0) = 0
    rw [a]
    exact Equiv.swap_apply_of_ne_of_ne da (by decide)
  · change y ((t ∘ z) 1) = A
    rw [b]
    exact Equiv.swap_apply_of_ne_of_ne db (by decide)
  exact (y.injective.ne (off i)).trans_eq (Equiv.swap_apply_left _ _)

namespace Cycle

include sphere in
theorem cut_step (g : Geometry G) (c : Cycle D u d) (ok : Vertex.Proper (disk D u) p)
    {P : Word k → Prop} (nz : a ≠ 0) (act : Turn (word D d p) a i)
    (after : ∀ j, j ≠ i → Turn (word D d p) a j → P (Dual.interval (word D d p) a i j)) :
    ∃ q, Vertex.Route (disk D u) p q ∧ P (word D d q) := by
  obtain ⟨l,e,h,q,r,y⟩ := Cycle.interval sphere g c ok nz act
  exact ⟨q,r,y.symm ▸ after l e h⟩

theorem reroot (c : Cycle D u d) (l : Fin k) : Cycle D u (fun i => d (l+i)) where
  mem _ := c.mem _
  inj := fun _ _ e => add_left_cancel (c.inj e)
  onto m mem := by
    obtain ⟨j,rfl⟩ := c.onto _ mem
    exact ⟨j-l,by rw [add_sub_cancel]⟩
  next i := by rw [c.next,add_assoc]

end Cycle

end
end FourColor.Augment.Local.Port.Dual
