import MettapediaFourColor.LocalPortSixClean

/-!
# Sealing an adjacent exposed pair

A single edge suffices. The other five rim edges still connect all
six bases and no circuit avoiding the rim is affected.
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
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)
open Moment.Six (PairAt)

open Moment.Phase.Region.Splice Moment.Phase.Region.Splice.Barrier
variable {M N : SimpleGraph V} {w : Fin 6 ↪ V} {r : V → F2} {W : Finset V}

namespace Clean

def closeEdge (M : SimpleGraph V) {a b : V} (e : G.Adj a b) : SimpleGraph V where
  Adj x y := M.Adj x y ∨ x = a ∧ y = b ∨ x = b ∧ y = a
  symm := by
    constructor
    rintro x y (f|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact .inl f.symm
    · exact .inr (.inr ⟨rfl,rfl⟩)
    exact .inr (.inl ⟨rfl,rfl⟩)
  loopless := by
    constructor
    rintro x (f|⟨rfl,h⟩|⟨rfl,h⟩)
    · exact f.ne rfl
    · exact e.ne h
    exact e.ne h.symm

omit [DecidableRel G.Adj] in
theorem full (c : Clean G M w i j) (e : G.Adj (w i) (w j)) :
    Local.Full G (closeEdge M e) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro x y (f|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact c.sub f
    · exact e
    exact e.symm
  · intro x y z f t
    by_cases h : x ∈ ({w i,w j} : Finset V)
    · have a (k : V) (b : (closeEdge M e).Adj x k) : x = w i ∧ k = w j ∨ x = w j ∧ k = w i :=
        b.resolve_left (fun v => c.out v h)
      have := e.ne
      rcases a y f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases a z t with ⟨l,rfl⟩|⟨l,rfl⟩ <;> grind
    have old (k : V) (b : (closeEdge M e).Adj x k) : M.Adj x k := by
      rcases b with b|⟨rfl,_⟩|⟨rfl,_⟩
      · exact b
      · simp at h
      simp at h
    exact c.unique (old y f) (old z t)
  intro x
  by_cases h : x ∈ ({w i,w j} : Finset V)
  · rcases (show x = w i ∨ x = w j by simpa using h) with rfl|rfl
    · exact ⟨_,.inr (.inl ⟨rfl,rfl⟩)⟩
    exact ⟨_,.inr (.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨y,f⟩ := c.meet _ h
  exact ⟨y,.inl f⟩

omit [DecidableRel G.Adj] in
theorem safe (c : Clean G M w i j) (e : G.Adj (w i) (w j)) :
    ¬Remote (G \ closeEdge M e) w := by
  rintro ⟨x,odd,avoid⟩
  have back {y} (p : (G \ M).Reachable x y) : (G \ closeEdge M e).Reachable x y := by
    rw [reachable_iff_reflTransGen] at p
    induction p with
    | refl => exact .refl _
    | @tail a b _ t ih =>
      refine ih.trans (Adj.reachable ⟨t.1,?_⟩)
      rintro (f|⟨rfl,_⟩|⟨rfl,_⟩)
      · exact t.2 f
      · exact avoid i ih
      exact avoid j ih
  have eq : (G \ M).Reachable x = (G \ closeEdge M e).Reachable x := by
    funext y
    exact propext ⟨back,Reachable.mono (by
      intro a b t
      exact ⟨t.1,fun v => t.2 (.inl v)⟩)⟩
  apply c.clear
  refine ⟨x,?_,fun k h => avoid k (back h)⟩
  intro even
  apply odd
  unfold EvenAt at *
  convert even using 2
  ext j
  simp only [Finset.mem_filter,eq]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem connect (all : ∀ t : Fin 6, t ≠ i → N.Adj (w t) (w (t + 1))) :
    ∀ x y, N.Reachable (w x) (w y) := by
  have down : ∀ a b : Fin 6, b ≠ a → (a - (b+1)).val < (a-b).val := by decide
  have path (x) : N.Reachable (w x) (w i) := by
    induction x using WellFounded.induction (measure (fun v => (i-v).val)).wf with
    | h x ih =>
      by_cases endAt : x = i
      · rw [endAt]
      exact (all x endAt).reachable.trans (ih (x+1) (down i x endAt))
  exact fun x y => (path x).trans (path y).symm

include g in
theorem gain (c : Clean G M w i (i + 1)) (side : ∀ t, G.Adj (w t) (w (t + 1)))
    (state : Narrow G r W) : ∃ q', Better G r q' := by
  have a : Around G (closeEdge M (side i)) w := by
    refine ⟨c.full (side i),connect (i := i) ?_⟩
    intro t ne
    refine ⟨side t,?_⟩
    rintro (f|⟨h,_⟩|⟨h,k⟩)
    · exact c.free t f
    · exact ne (w.injective h)
    exact (show ∀ x y : Fin 6, x = y+1 → x+1 ≠ y by decide) t i (w.injective h) (w.injective k)
  exact a.gain g i state (c.safe (side i))

end Clean

end
end FourColor.Augment.Local.Port.Dual
