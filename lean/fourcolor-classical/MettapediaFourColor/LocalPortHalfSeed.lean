import MettapediaFourColor.LocalPortSlopeCount
/-!
# Forbidden projections before comparing the two directions
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h r s : V} {b : Fin 7 → V}

namespace Rows
open Triangle.Frame (write restore)
variable (f : Rows R x y h b r s) [G.LocallyFinite]
  {P : (V → Ink) → Prop} (geo : WheelGeometricDomain.Data R)
  (st : Stable (flat G x y h b) P)
include f geo

local notation "O" => flat G x y h b
local notation "T" => rim b r s
local notation "J" => b 4

theorem write_near [DecidableEq V] (p : V → Ink) (a c d : Ink) :
    let q := write p x y J a c d
    (Vertex.Proper O q ↔ Vertex.Proper O p) ∧
      q ∘ T = p ∘ T ∧ q x = a ∧ q y = c ∧ q J = d := by
  let q := write p x y J a c d
  have same {i} (s : ¬patch x y h b i) : q i = p i := by
    simp only [patch, Triangle.inside, not_or] at s
    simp [q, write, s.1.1, s.1.2.1, s.2]
  have sub {i j} (e : (O).Adj i j) : ¬patch x y h b i := fun m =>
    m.elim e.1 e.2.2.1
  refine ⟨⟨fun ok i j e => ?_, fun ok i j e => ?_⟩,
    funext fun i => same ?_, ?_⟩
  · rw [← same (sub e), ← same (sub e.symm)]
    exact ok e
  · exact (same (sub e)).trans_ne ((ok e).trans_eq (same (sub e.symm)).symm)
  · rw [turn]
    exact f.outside geo (-i)
  have g := f.core.frame geo
  simp [write, g.xy.ne, (g.freeX 4).symm, (g.freeY 4).symm]

theorem near_ok (p : V → Ink) (ok : Vertex.Proper O p)
    (side : exceptH (p ∘ T) (p x) (p y) (p J)) :
    Vertex.Proper (erase G (· = h)) p := by
  obtain ⟨⟨xy, xv, xn, xm, yu, yv⟩, jk, jr, js, ju, yj⟩ := side
  have g := f.core.frame geo
  have atCentre {i k} (a : Triangle.inside x y J i)
      (e : (erase G (· = h)).Adj i k) : p i ≠ p k := by
    rcases a with rfl|rfl|rfl
    · rcases (g.first _).mp e.2.2 with rfl|rfl|rfl|rfl|rfl
      exacts [xy, (e.2.1 rfl).elim, xm, xn, xv]
    · rcases (g.second _).mp e.2.2 with rfl|rfl|rfl|rfl|rfl
      exacts [(e.2.1 rfl).elim, xy.symm, yv, yu, yj]
    obtain ⟨k, rfl⟩ := f.cap.covers e.2.2
    fin_cases k
    exacts [yj.symm, ju, js, jr, jk, (e.2.1 rfl).elim]
  have off {i} (a : ¬Triangle.inside x y J i) (h' : i ≠ h) :
      ¬Triangle.inside x y h i ∧ i ≠ J := by
    simp only [Triangle.inside, not_or] at a ⊢
    exact ⟨⟨a.1, a.2.1, h'⟩, a.2.2⟩
  intro i k e
  by_cases a : Triangle.inside x y J i
  · exact atCentre a e
  by_cases c : Triangle.inside x y J k
  · exact (atCentre c e.symm).symm
  exact ok ⟨(off a e.1).1, (off c e.2.1).1, (off a e.1).2, (off c e.2.1).2, e.2.2⟩

include st in
theorem restore_near [Fintype V] [DecidableEq V] (p) (hp : p ∈ slice O P) {a c d : Ink}
    (side : exceptH (p ∘ T) a c d) :
    let q := write p x y J a c d
    q ∈ slice (erase G (· = h)) P ∧
      q ∘ Triangle.third x y b = near (p ∘ T) a c d := by
  obtain ⟨ok, yes⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨free, same, L, M, N⟩ := f.write_near geo p a c d
  have eq : O = erase (erase G (· = h)) (Triangle.inside x y J) := by
    ext i j
    simp only [flat, erase, Triangle.inside]
    tauto
  have reach : Vertex.Route O p (write p x y J a c d) := by
    rw [eq]
    exact restore _ _ _ _ _ _ _
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.near_ok geo _ (free.mpr ok) ?_,
    (st ok reach).mpr yes⟩, ?_⟩
  · simpa only [same, L, M, N] using side
  funext k
  fin_cases k
  exacts [L, M, N, congrFun same 1, congrFun same 0, congrFun same 7]

end Rows

end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
