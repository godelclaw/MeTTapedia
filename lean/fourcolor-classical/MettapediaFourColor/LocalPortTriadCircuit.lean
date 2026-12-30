import MettapediaFourColor.LocalPortTriadPhase

/-!
# One fixed direction leaves exactly a system of parity equations
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x u v w : W} {p q r : W → Ink} {z : Fin 5 → W}
open Moment.Chamber.SideBit.Junction
variable {d : Ink} {b : W → F2} {H : SimpleGraph W}

inductive Demands (H : SimpleGraph W) (z : Fin 5 → W) (p q r : W → Ink) (d : Ink) :
    W → W → F2 → Prop
  | anchor (i : Fin 5) : Demands H z p q r d (z 0) (z i) 0
  | axis {u v : W} (h : H.Adj u v) (e : p u + p v = d) : Demands H z p q r d u v 0
  | clash {u v w : W} (a : H.Adj u v) (f : H.Adj v w) (g : H.Adj w u)
      (cross : p u + p v ≠ d) (same : spin q u v w = spin r u v w) :
      Demands H z p q r d u v (target p q u v w)

theorem steady (u : Solves (Demands H z p q r d) b) : Steady H p d b :=
  fun _ _ e h => u (.axis e h)

theorem fix (u : Solves (Demands H z p q r d) b) :
    ∃ c, Solves (Demands H z p q r d) c ∧ ∀ i, c (z i) = 0 := by
  refine ⟨fun i => b (z 0) + b i,?_,fun i => u (.anchor i)⟩
  intro i j k l
  exact (show ∀ x y z : F2, x+y+(x+z) = y+z by decide +kernel) _ _ _ |>.trans (u l)

variable [Finite W]

theorem corrected (hp : Vertex.Proper H p) (hq : Vertex.Proper H q)
    (hr : Vertex.Proper H r) (nz : d ≠ 0) (h : Solves (Demands H z p q r d) b) :
    Law H (adjust p d b) q r := by
  intro i j k a f g m
  have t := Vertex.route_proper hp (steady_move hp nz (steady h))
  have cross {u v w} (e : H.Adj u v) (a : H.Adj v w) (k : H.Adj w u)
      (y : p u + p v ≠ d) (l : Uniform (adjust p d b) q r u v w) : False :=
    (request hp hq nz (steady h) e a k y).mpr (h (.clash e a k y l.2)) l.1
  by_cases y : p i + p j = d
  · have c : p j + p k ≠ d := by
      rw [← y,add_comm (p j)]
      exact fun he => hp g (add_right_cancel he)
    apply cross f g a c
    unfold Uniform
    rw [← cyclic t a f g,← cyclic hq a f g,← cyclic hr a f g]
    exact m
  exact cross a f g y m

/-- An adjustment uses one bit on each whole component in direction d.
The free components include all those disjoint from the five sites. -/
def Repair (H : SimpleGraph W) (z : Fin 5 → W) (p q r : W → Ink) (d : Ink) (b : W → F2) :=
  Steady H p d b ∧ (∀ i, b (z i) = 0) ∧ Law H (adjust p d b) q r

theorem decide_repair (hp : Vertex.Proper H p) (hq : Vertex.Proper H q)
    (hr : Vertex.Proper H r) (nz : d ≠ 0) :
    (∃ b, Repair H z p q r d b) ↔
      Moment.Chamber.SideBit.Junction.Balanced (Demands H z p q r d) := by
  rw [← solve]
  constructor
  · rintro ⟨b,t,f,l⟩
    refine ⟨b,?_⟩
    intro i j k e
    cases e with
    | anchor m => rw [f,f,zero_add]
    | axis a k => exact t a k
    | clash a c g y m =>
      exact (request hp hq nz t a c g y).mp (fun s => l a c g ⟨s,m⟩)
  rintro ⟨_,u⟩
  obtain ⟨c,h,f⟩ := fix u
  exact ⟨c,steady h,f,corrected hp hq hr nz h⟩

theorem update (t : Triple G x z p q r) (nz : d ≠ 0)
    (h : Moment.Chamber.SideBit.Junction.Balanced (Demands (holeAt G x) z p q r d)) :
    ∃ p', Vertex.Route (holeAt G x) p p' ∧ Triple G x z p' q r ∧ Law (holeAt G x) p' q r := by
  obtain ⟨b,s,k,l⟩ := (decide_repair t.left t.middle t.right nz).mpr h
  have a := steady_move t.left nz s
  refine ⟨_,a,⟨Vertex.route_proper t.left a,t.middle,t.right,?_,t.next,t.last⟩,l⟩
  intro i
  simp only [adjust,step,k i,ite_true,t.old i]


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
