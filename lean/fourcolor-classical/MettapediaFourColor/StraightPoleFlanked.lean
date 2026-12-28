import MettapediaFourColor.StraightPoleOrientGap
import MettapediaFourColor.LocalPortTernaryFlanked
import MettapediaFourColor.StraightPoleArcRun

/-!
# Every exposed hexagon with low neighbours and pentagonal flanks can be filled
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port Port.Wheel Parallel.Ternary Dual

def ArcDisks (geo : WheelGeometricDomain.Data R) :=
  ∀ {n : ℕ} (e : G.Dart) (deg : G.degree e.fst = n + 5)
    {s : ℕ} (O : Layout n (s + 2)), 0 < s → Divided O geo e deg

theorem flanked_route (disks : ArcDisks geo)
    (vp : G.Adj v p) (vy : G.Adj v y) (vq : G.Adj v q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q)
    (dp : G.degree p = 5) (dy : G.degree y = 6) (dq : G.degree q = 5)
    (low : ∀ r, G.Adj y r → v ≠ r → G.degree r ≤ 6)
    {field : W → Ink} (ok : Vertex.Proper (Arc.graph G y v) field) :
    ∃ z, Vertex.Route (Arc.graph G y v) field z ∧ Vertex.Proper G z := by
  obtain ⟨e,fst,ex,shape⟩ := orient_gap geo (n := 1) vp vy vq yp yq ne dp dy dq low
  have deg : G.degree e.fst = 1+5 := by rw [fst,dy]
  let w := fun i : Index 1 => G.degree (petal R e (-i)) - 4
  have small (i : Index 1) (hi : i ≠ Arc.last 1) : w i = 1 ∨ w i = 2 := by
    unfold w
    rcases shape i hi with a|⟨_,_,a⟩ <;> omega
  have a := small 1 (by decide)
  have b := small 2 (by decide)
  have c := small 3 (by decide)
  let O := flanked (w 1) (w 2) (w 3)
  have span : Arc.Span O := flanked_span (by omega) (by omega) (by omega)
  have run (i : Index 1) (hi : i ≠ Arc.last 1) :
      G.degree (petal R e (-i)) = O.width i + 4 := by
    have mid (j : Index 1) : G.degree (petal R e (-j)) = w j + 4 :=
      (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) (geo.minimum_degree _))).symm
    fin_cases i
    · exact (shape 0 hi).resolve_right (fun k => k.1 rfl)
    · exact mid 1
    · exact mid 2
    · exact mid 3
    · exact (shape 4 hi).resolve_right (fun k => k.2.1 rfl)
    · exact (hi rfl).elim
  have law := exposed_route geo O span e deg run (disks (n := 1) e deg O (by omega))
    (flanked_repair a b c) (field := field)
  rw [fst,ex] at law
  exact law ok

end
end FourColor.Augment.Local.Straight.Surround
