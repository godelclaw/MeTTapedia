import MettapediaFourColor.LocalPortTurnRow
import MettapediaFourColor.StraightBranchReadLong
import MettapediaFourColor.StraightPoleOpenFive

/-!
# Reading a fan from one open hub

The small fan and the two longer rows use different descriptions of the
boundary. All can start with one colouring missing just the hub.
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port Port.Wheel Port.Dual Dual.Moment Parallel Parallel.Ternary.Window Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {x : W} {p : W → Ink}

variable [Finite W] {n : ℕ}

include geo

theorem read_places (d : G.Dart) (num : G.degree d.fst = n + 5)
    {r : Index n → W} (o : RimAt R d.fst r) (start : r 0 = d.snd) :
    ∀ i, r i = petal R d (-i) := by
  have move (i : Index n) : r i = petal R d (-i) → r (i+1) = petal R d (-(i+1)) := by
    intro e
    have step : WheelNeighborhood.next (NeZero.pos (n+5)) (-(i+1)) = -i := by
      have q (t : Index n) : WheelNeighborhood.next (NeZero.pos (n+5)) t = t+1 := by
        apply Fin.ext
        simp [WheelNeighborhood.next, Fin.val_add]
      rw [q,neg_add,add_assoc,neg_add_cancel,add_zero]
    have c := WheelNeighborhood.corner R d geo.cyclic num (NeZero.pos _) (-(i+1))
    rw [step] at c
    exact corner_left_unique (show Corner R d.fst (r (i+1)) (petal R d (-i))
      from e ▸ o.order i) c
  intro i
  induction i using Fin.induction with
  | zero => rw [neg_zero,start]; rfl
  | succ i ih =>
    have inc : (i.castSucc : Index n) + 1 = i.succ := by
      apply Fin.ext
      simp
    exact inc ▸ move i.castSucc ih

theorem opening_window (disk : MultiDisks geo)
    (num : G.degree x = n + 5) {r : Index n → W} (o : RimAt R x r)
    {f : Index n → ℕ} (works : Works f) (test : Matches f (fun i => G.degree (r i)))
    (ok : Vertex.Proper (Moment.erase G (· = x)) p) : ∃ q, Vertex.Proper G q := by
  let d : G.Dart := ⟨(x,r 0),o.spoke 0⟩
  have read : Matches f (fun i => G.degree (petal R d (-i))) := by
    intro i
    dsimp only
    rw [← read_places geo d num o rfl]
    exact test i
  have a : Vertex.Proper (MultiArc.graph (keeps f) R d) p :=
    fun _ _ e => ok ⟨fun z => e.1 (.inl z),fun z => e.2.1 (.inl z),e.2.2⟩
  obtain ⟨_,plan,solves,_⟩ := works
  obtain ⟨q,_,proper⟩ := multi_from geo d num disk plan solves (window_width geo d read) a
  exact ⟨q,proper⟩

theorem opening_row {d : ℕ} [NeZero d] (disk : MultiDisks geo)
    (num : G.degree x = d) {r : Fin d → W} (o : RimAt R x r)
    (lo : 6 ≤ d) (hi : d ≤ 7) (h : ∀ i, i.val + 3 < d → G.degree (r i) = 5)
    (ok : Vertex.Proper (Moment.erase G (· = x)) p) : ∃ q, Vertex.Proper G q := by
  rcases (show d = 6 ∨ d = 7 by omega) with rfl|rfl
  · refine opening_window geo disk num (o.add 5) shortFan_works ?_ ok
    intro i
    fin_cases i
    · exact .inl rfl
    · exact .inr (h 0 (by change 0+3 < 6; decide))
    · exact .inr (h 1 (by change 1+3 < 6; decide))
    · exact .inr (h 2 (by change 2+3 < 6; decide))
    · exact .inl rfl
    · exact .inl rfl
  refine opening_window geo disk num (o.add 6) fourFan_works ?_ ok
  intro i
  fin_cases i
  · exact .inl rfl
  · exact .inr (h 0 (by change 0+3 < 7; decide))
  · exact .inr (h 1 (by change 1+3 < 7; decide))
  · exact .inr (h 2 (by change 2+3 < 7; decide))
  · exact .inr (h 3 (by change 3+3 < 7; decide))
  · exact .inl rfl
  · exact .inl rfl

open Plate

theorem opening_chart {P : Plate} {z : P.Label → W} (room : P.Boundary)
    (chart : Chart P R z) (disk : Divides (P.chartGraph G z) (z ∘ P.rim))
    (j : P.Cell) (hub : z (P.base j) = x)
    {l : List (Pick P.k)} (cover : P.Covers l)
    (solve : ∀ w, RimWord.Proper w → Reaches (Pick.Fills l) w)
    (ok : Vertex.Proper (Moment.erase G (· = x)) p) : ∃ q, Vertex.Proper G q := by
  have a : Vertex.Proper (P.chartGraph G z) p := fun _ _ e =>
    ok ⟨fun t => e.1 ⟨j,hub.trans t.symm⟩,fun t => e.2.1 ⟨j,hub.trans t.symm⟩,e.2.2⟩
  obtain ⟨q,_,proper⟩ := chart.route geo room disk a (possible _ _ cover)
    (solve _ (fun i => a (chart.sides geo room i)))
  exact ⟨q,proper⟩

end
end FourColor.Augment.Local.Straight.Surround
