import MettapediaFourColor.LocalPortTandemPaint

/-!
# Any colouring off the middle pentagon suffices
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Plate SimpleGraphDartRotation
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {z : Fin 17 → W} (h : Chart frame R z)
  {q : W → Ink}
include geo h

theorem start (ok : ∀ ⦃x y⦄, G.Adj x y → x ≠ z 0 → y ≠ z 0 → q x ≠ q y) :
    Start (q ∘ z ∘ frame.rim) := by
  have far (i : Fin 17) (e : i ≠ 0) : z i ≠ z 0 := by
    rcases Plate.split (P := frame) i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact fun a => e (congrArg frame.base
        (h.centres geo room (show (z ∘ frame.base) j = (z ∘ frame.base) (0 : Fin 7) from a)))
    exact fun a => h.outside geo room j ⟨(0 : Fin 7),a.symm⟩
  have different (i : Fin 7) (j : Fin 17) (a : frame.AtCell i j ∧ i ≠ 0 ∧ j ≠ 0) :
      q (z (frame.base i)) ≠ q (z j) :=
    ok (h.adj a.1) (far _ (fun t => a.2.1 (Fin.ext (congrArg (fun u : Fin 17 => u.val) t)))) (far _ a.2.2)
  exact ⟨q (z 1),q (z 2),q (z 3),q (z 4),q (z 5),q (z 6),
    different 2 5 (by decide +kernel),
    ⟨different 1 7 (by decide +kernel),
     different 1 8 (by decide +kernel),
     different 1 9 (by decide +kernel),
     different 2 11 (by decide +kernel),
     different 2 12 (by decide +kernel),
     different 3 9 (by decide +kernel),
     different 3 10 (by decide +kernel),
     different 3 11 (by decide +kernel),
     different 1 2 (by decide +kernel),
     different 3 1 (by decide +kernel),
     different 3 2 (by decide +kernel)⟩,
    different 4 7 (by decide +kernel),
    different 4 16 (by decide +kernel),
    different 4 15 (by decide +kernel),
    different 5 13 (by decide +kernel),
    different 5 12 (by decide +kernel),
    different 6 15 (by decide +kernel),
    different 6 14 (by decide +kernel),
    different 6 13 (by decide +kernel),
    different 4 5 (by decide +kernel),
    different 6 4 (by decide +kernel),
    different 6 5 (by decide +kernel)⟩

theorem repair (disk : Divides (frame.chartGraph G z) (z ∘ frame.rim))
    (ok : ∀ ⦃x y⦄, G.Adj x y → x ≠ z 0 → y ≠ z 0 → q x ≠ q y) :
    ∃ f, Vertex.Route (frame.chartGraph G z) q f ∧ Vertex.Proper G f := by
  have good : Vertex.Proper (frame.chartGraph G z) q :=
    fun _ _ e => ok e.2.2 (fun t => e.1 ⟨(0 : Fin 7),t.symm⟩)
      (fun t => e.2.1 ⟨(0 : Fin 7),t.symm⟩)
  exact h.route geo room disk good paint
    (reach (fun i => good (h.sides geo room i)) (start geo h ok))

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
