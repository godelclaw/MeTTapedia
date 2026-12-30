import MettapediaFourColor.LocalPortBinarySector

/-!
# Linear tests on the simultaneous edge labels of a disk
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Ledger

variable {ι : Type} {k : ℕ} [NeZero k] {z : Fin k → W}

theorem close (int : Contour.Integrates H)
    (rim : ∀ i, H.Adj (z i) (z (i + 1))) {w : W → W → F2}
    (sym : ∀ i j, H.Adj i j → w i j = w j i) (flat : Contour.Flat H w) :
    ∑ i, w (z i) (z (i+1)) = 0 := by
  classical
  let f (i j : W) := if H.Adj i j then w i j else 0
  have on {i j} (e : H.Adj i j) : f i j = w i j := ite_eq_left e
  have swap : ∀ i j, f i j = f j i := by
    intro i j
    by_cases h : H.Adj i j
    · rw [on h,on h.symm,sym i j h]
    simp only [f,ite_eq_right h,ite_eq_right (mt Adj.symm h)]
  have sum : Contour.Flat H f := by
    intro i j l a b c
    rw [on a,on b,on c,flat i j l a b c]
  obtain ⟨v,d⟩ := int f swap sum
  have rot : ∑ i, v (z (i+1)) = ∑ i, v (z i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin k)) (fun i => v (z i))
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => (d (rim i)).trans (on (rim i))
  rw [← eq,Finset.sum_add_distrib,rot]
  exact (show ∀ x : F2, x+x = 0 by decide +kernel) _

/-- The same side type must receive the same increment at every occurrence. -/
structure Labels (H : SimpleGraph W) (ι : Type) where
  edge : W → W → ι
  swap : ∀ i j, edge i j = edge j i

variable {α : Type} {s : Labels H ι} {d : ι → α → F2}

def Laws (s : Labels H ι) (d : ι → α → F2) :=
  ∀ ⦃i j l⦄, H.Adj i j → H.Adj j l → H.Adj l i →
    d (s.edge i j) + (d (s.edge j l) + d (s.edge l i)) = 0

def Reads (s : Labels H ι) (d : ι → α → F2) (u : W → α → F2) :=
  ∀ ⦃i j⦄, H.Adj i j → u i + u j = d (s.edge i j)

theorem Laws.lift (law : Laws s d) (int : Contour.Integrates H) :
    ∃ u, Reads s d u := by
  let w (a : α) (i j : W) := d (s.edge i j) a
  have sym : ∀ a i j, w a i j = w a j i := by
    intro a i j
    simp only [w,s.swap i j]
  have ok : ∀ a, Contour.Flat H (w a) :=
    fun a _ _ _ e f g => congrFun (law e f g) a
  choose v h using fun a => int (w a) (sym a) (ok a)
  exact ⟨fun i a => v a i,fun _ _ e => funext fun a => h a e⟩

theorem Laws.linear (law : Laws s d) (int : Contour.Integrates H)
    (rim : ∀ i, H.Adj (z i) (z (i + 1))) :
    ∑ i, d (s.edge (z i) (z (i+1))) = 0 := by
  ext a
  simp only [Finset.sum_apply,Pi.zero_apply]
  exact close int rim (w := fun i j => d (s.edge i j) a)
    (fun i j _ => by rw [s.swap i j]) (fun _ _ _ e f g => congrFun (law e f g) a)

end Ledger

end
end FourColor.Augment.Local.Port.Vertex.Binary
