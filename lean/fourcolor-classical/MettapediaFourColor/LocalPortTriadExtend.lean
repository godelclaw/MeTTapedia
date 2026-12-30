import MettapediaFourColor.LocalPortTriadGlobal

/-!
# A canonical ternary extension through a missing pentagon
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
variable {W : Type} {G : SimpleGraph W} {x u v w : W} {p : W → Ink} {z : Fin 5 → W}
  {k : Fin 5}

def spoke (a : Ink) : Trit :=
  if a = (0,1) then 0 else if a = (1,1) then 1 else 2

def extend (x : W) (p : W → Ink) (i j : W) : Trit :=
  if i = x then spoke (p j) else if j = x then spoke (p i) else hue p i j

def window (i : Fin 5) : Trit := ![0,0,1,1,1] i

structure Input (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (k : Fin 5)
    (p : W → Ink) : Prop where
  outer : Vertex.Proper (holeAt G x) p
  row : Fits z p k

theorem mirrored (x : W) (p : W → Ink) (i j : W) : extend x p i j = extend x p j i := by
  by_cases a : i = x
  · subst i; by_cases b : j = x <;> simp [extend,b]
  by_cases b : j = x
  · simp [extend,a,b]
  simp only [extend,ite_eq_right a,ite_eq_right b,hue_comm p i j]

theorem signature : ∀ i : Fin 5,
    spoke (letter i) + tint (letter i + letter (i+1)) + spoke (letter (i+1)) = 0 ∧
    spoke (letter i) - tint (letter i + letter (i+1)) = window i := by decide +kernel

theorem window_at (a : Ring G x z) (u : Fits z p k) (i : Fin 5) :
    extend x p x (z i) + extend x p (z i) (z (i+1)) + extend x p (z (i+1)) x = 0 ∧
    orientation (extend x p) x (z i) (z (i+1)) = window (i-k) := by
  simp only [orientation,extend,ite_true,ite_eq_right (a.center i).ne.symm,
    ite_eq_right (a.center (i+1)).ne.symm,hue,u _,show i+1-k = i-k+1 by abel]
  exact signature _

theorem join_at (a : Ring G x z) (cyc : Blink.Cyclic G z) (d : Fits z p k)
    (e : G.Adj x u) (f : G.Adj u v) (g : G.Adj v x) :
    extend x p x u + extend x p u v + extend x p v x = 0 := by
  obtain ⟨i,rfl⟩ := a.full _ e
  obtain ⟨j,rfl⟩ := a.full _ g.symm
  rcases cyc i j f with rfl|rfl
  · exact (window_at a d i).1
  rw [mirrored x p x _,mirrored x p (z (j+1)) (z j),mirrored x p (z j) x]
  convert (window_at a d j).1 using 1
  ac_rfl

theorem Input.sums (u : Input G x z k p) (a : Ring G x z) (cyc : Blink.Cyclic G z) :
    Conserves G (extend x p) := by
  intro i j l e f g
  by_cases hi : i = x
  · subst i; exact join_at a cyc u.row e f g
  by_cases hj : j = x
  · subst j
    rw [add_assoc,add_comm]
    exact join_at a cyc u.row f g e
  by_cases hl : l = x
  · subst l
    rw [add_comm,← add_assoc]
    exact join_at a cyc u.row g e f
  simp only [extend,ite_eq_right hi,ite_eq_right hj,ite_eq_right hl]
  exact (same_three _ _ _ (u.outer ⟨hi,hj,e⟩) (u.outer ⟨hj,hl,f⟩) (u.outer ⟨hl,hi,g⟩)).1


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
