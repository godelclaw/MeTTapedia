import MettapediaFourColor.LocalPortPlateReflection

/-!
# Reverse a boundary without repeating its colouring proof
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord PlanarCuts
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}


open Fin.NatCast
variable (P : Plate)

def swap (i : P.Label) : P.Label :=
  Fin.addCases (motive := fun _ => P.Label) P.base (fun j => P.rim (-j)) i

def back : Plate where
  n := P.n
  k := P.k
  long := P.long
  row c := (P.row c).reverse.map P.swap
  positive c := by simpa using P.positive c

theorem swap_base (i : P.Cell) : P.swap (P.base i) = P.base i := by
  simp [swap,base]

theorem swap_rim (i : P.Site) : P.swap (P.rim i) = P.rim (-i) := by
  simp [swap,rim]

def mirrors : Prop := ∀ (c : P.Cell) (i : Fin (P.back.count c)),
    P.Step c (P.swap (P.back.tip c (P.back.succ c i))) (P.swap (P.back.tip c i))

variable {P} {z : P.Label → W}

theorem Chart.backwards (h : Chart P (reflect R) z) (m : P.mirrors) :
    Chart P.back R (z ∘ P.swap) := by
  constructor
  · intro c
    change G.degree (z (P.swap (P.base c))) = _
    rw [P.swap_base c,h.size c]
    simp [count,back]
  intro c i
  have t := reflect_corner.mp (h.corner (m c i))
  change Corner R (z (P.swap (P.base c))) _ _
  rw [P.swap_base c]
  exact t

theorem back_graph (G : SimpleGraph W) (z : P.Label → W) :
    P.back.chartGraph G (z ∘ P.swap) = P.chartGraph G z := by
  have support_eq : P.back.support (z ∘ P.swap) = P.support z := by
    funext w
    change (∃ i : P.Cell, z (P.swap (P.base i)) = w) = _
    simp only [swap_base]
    rfl
  ext u v
  change (¬P.back.support _ _ ∧ ¬P.back.support _ _ ∧ G.Adj u v) ↔ _
  rw [support_eq]
  rfl

omit [G.LocallyFinite] in
theorem back_disk (disk : Divides (P.back.chartGraph G (z ∘ P.swap))
    ((z ∘ P.swap) ∘ P.back.rim)) : Divides (P.chartGraph G z) (z ∘ P.rim) := by
  rw [back_graph] at disk
  have h := reverse_divides disk
  have eq : (fun i : P.Site => z (P.swap (P.rim (-i)))) = z ∘ P.rim := by
    funext i
    rw [swap_rim,neg_neg]
    rfl
  rw [← eq]
  exact h

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
