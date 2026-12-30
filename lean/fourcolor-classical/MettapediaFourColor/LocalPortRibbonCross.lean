import MettapediaFourColor.LocalPortRibbonPrepare
import MettapediaFourColor.LocalPortBinaryFiber

/-!
# Two colours can be exchanged without moving the fourth at a six-site opening
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Dual.Moment RimWord
open Crown (ink)
namespace Joint
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {a : Ink} {i j : Fin 6} {kind left : Bool}

/-- The two central words, distinguished by the order of the last pair. -/
def face (kind : Bool) : Word 6 :=
  ![0,ink 1,ink 2,0,if kind then ink 1 else ink 2,if kind then ink 2 else ink 1]

def direction (left : Bool) : Ink := if left then ink 2 else ink 1

/-- Two sites alternate with two others on the six-cycle. -/
def cross (kind left : Bool) : Probe 6 :=
  ⟨layer (direction left) (face kind), if left then 0 else 3, if left then 1 else 2,
   if left then 3 else 0, if left = kind then 4 else 5,if left then 0 else 1⟩

abbrev side (w : Word 6) (a : Ink) (i j : Fin 6) :=
  j = i ∨ (i + 1 = j ∨ j + 1 = i) ∧ w i + w j = a

abbrev covered (w : Word 6) (a : Ink) (i j : Fin 6) :=
  ∀ k, side w a i k ∨ side w a j k ∨ (w k ≠ w i ∧ w k ≠ w i + a)

def change (w : Word 6) (a : Ink) (i : Fin 6) : Word 6 :=
  fun k => if side w a i k then w k + a else w k

def wing (kind left : Bool) : Word 6 :=
  change (face kind) (direction left) (cross kind left).x

theorem reach (e : ∀ i, H.Adj (z i) (z (i + 1))) (h : p ∘ z = w)
    (s : side w a i j) : (chains H p a).Reachable (z i) (z j) := by
  rcases s with rfl|⟨d,k⟩
  · exact .rfl
  have adj : H.Adj (z i) (z j) := by
    rcases d with d|d
    · rw [← d]; exact e _
    rw [← d]; exact (e _).symm
  rw [← h] at k
  exact SimpleGraph.Adj.reachable (G := chains H p a) ⟨adj,k⟩

theorem read (e : ∀ i, H.Adj (z i) (z (i + 1))) (h : p ∘ z = w)
    (cover : covered w a i j) (apart : ¬ (chains H p a).Reachable (z i) (z j)) :
    Vertex.flip H p a (z i) ∘ z = change w a i := by
  funext k
  have eq : p (z k) = w k := congrFun h k
  by_cases s : side w a i k
  · exact (ite_eq_left (reach e h s)).trans ((congrArg (· + a) eq).trans (ite_eq_left s).symm)
  have miss : ¬ (chains H p a).Reachable (z i) (z k) := by
    intro walk
    rcases cover k with t|t|⟨t,u⟩
    · exact s t
    · exact apart (walk.trans (reach e h t).symm)
    have f : p (z i) = w i := congrFun h i
    rcases two_colours walk with r|r
    · exact t (eq.symm.trans (r.trans f))
    exact u (eq.symm.trans (r.trans (congrArg (· + a) f)))
  exact (ite_eq_right miss).trans (eq.trans (ite_eq_right s).symm)

theorem table (kind left : Bool) :
    let d := cross kind left
    let m := direction left
    d.Valid ∧ m ≠ 0 ∧ covered (face kind) m d.x d.u ∧ covered (face kind) m d.y d.v ∧
    Chamber.Fill (change (face kind) m d.y) ∧
    (face kind) d.x ≠ ink 3 ∧ (face kind) d.x + m ≠ ink 3 := by
  cases kind <;> cases left <;> decide +kernel

/-- A switch on the exposed arc either finishes at once or realizes
the prescribed wing, preserving the sites of the fourth colour. -/
theorem respond (d : Divides H z) (e : ∀ i, H.Adj (z i) (z (i + 1)))
    (h : p ∘ z = face kind) (left : Bool)
    (no : ∀ q, Vertex.Step H p q → ¬ Chamber.Fill (q ∘ z)) :
    ∃ q, Vertex.Step H p q ∧ (∀ t, q t = ink 3 ↔ p t = ink 3) ∧
      q ∘ z = wing kind left := by
  let c := cross kind left
  let m := direction left
  obtain ⟨ok,nz,xs,ys,win,nx,nm⟩ := table kind left
  by_cases b : (chains H p m).Reachable (z c.x) (z c.u)
  · have eq : layer m (p ∘ z) = c.mask := by rw [h]; rfl
    have r := Moment.separated d ok eq b
    have step : Vertex.Step H p (Vertex.flip H p m (z c.y)) := ⟨m,nz,_,rfl⟩
    apply (no _ step).elim
    rw [read e h ys r]
    exact win
  refine ⟨Vertex.flip H p m (z c.x),⟨m,nz,_,rfl⟩,?_,read e h xs b⟩
  intro t
  unfold Vertex.flip
  split
  · next r =>
      have f : p (z c.x) = face kind c.x := congrFun h _
      rcases two_colours r with q|q
      · rw [q,f]
        exact iff_of_false nm nx
      rw [q,f,add_assoc]
      have self : m + m = 0 := (show ∀ m : Ink, m + m = 0 by decide +kernel) _
      rw [self,add_zero]
      exact iff_of_false nx nm
  rfl

end Joint

end
end FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
