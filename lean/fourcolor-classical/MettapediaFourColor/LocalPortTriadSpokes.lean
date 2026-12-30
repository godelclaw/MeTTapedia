import MettapediaFourColor.LocalPortTriadInk

/-!
# Closing the five boundary edges by three shifted words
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

def letter := row (0 : Ink) (1,0) (0,1) (1,1)

def Fits (z : Fin 5 → W) (p : W → Ink) (i : Fin 5) :=
  ∀ j, p (z j) = letter (j - i)

structure Triple (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (p q r : W → Ink) : Prop where
  left : Vertex.Proper (holeAt G x) p
  middle : Vertex.Proper (holeAt G x) q
  right : Vertex.Proper (holeAt G x) r
  old : Fits z p 0
  next : Fits z q 2
  last : Fits z r 3

def post (a : Ink) : Trit :=
  if a = 0 then 1 else if a = (0,1) then 0 else 2

def edge (x : W) (p q r : W → Ink) (u v : W) : Ink :=
  dye (if u = x then post (r v) else if v = x then post (r u) else tri p q r u v)

theorem symmetric (x : W) (p q r : W → Ink) (u v : W) :
    edge x p q r u v = edge x p q r v u := by
  by_cases a : u = x
  · subst u; by_cases b : v = x <;> simp [edge,b]
  by_cases b : v = x
  · simp [edge,b,a]
  simp only [edge,ite_eq_right a,ite_eq_right b,tri,hue_comm p u v,hue_comm q u v,hue_comm r u v]

def strokes (i : Fin 5) : Trit := ![1,0,2,1,2] i

def ribbon (i : Fin 5) : Trit := ![2,1,0,0,0] i

theorem basic : ∀ i : Fin 5,
    post (letter (i-3)) = strokes i ∧
    tri (fun j => letter (j-0)) (fun j => letter (j-2)) (fun j => letter (j-3)) i (i+1) = ribbon i ∧
    dye (strokes i) + (dye (ribbon i) + dye (strokes (i+1))) = 0 := by decide +kernel

theorem rim_balance (g : Ring G x z) (t : Triple G x z p q r) (i : Fin 5) :
    edge x p q r x (z i) + (edge x p q r (z i) (z (i+1)) + edge x p q r (z (i+1)) x) = 0 := by
  have b : tri p q r (z i) (z (i+1)) = ribbon i := by
    refine Eq.trans ?_ (basic i).2.1
    simp only [tri,hue,t.old _,t.next _,t.last _]
  simp only [edge,ite_true,ite_eq_right (g.center i).ne.symm,ite_eq_right (g.center (i+1)).ne.symm,
    b,t.last _,(basic i).1,(basic (i+1)).1]
  exact (basic i).2.2

theorem hub (g : Ring G x z) (c : Blink.Cyclic G z) (t : Triple G x z p q r)
    (a : G.Adj x u) (b : G.Adj u v) (d : G.Adj v x) :
    edge x p q r x u + (edge x p q r u v + edge x p q r v x) = 0 := by
  obtain ⟨i,rfl⟩ := g.full _ a
  obtain ⟨j,rfl⟩ := g.full _ d.symm
  rcases c i j b with rfl|rfl
  · exact rim_balance g t i
  rw [symmetric x p q r x _,symmetric x p q r (z (j+1)) (z j),symmetric x p q r (z j) x]
  convert rim_balance g t j using 1
  ac_rfl


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
