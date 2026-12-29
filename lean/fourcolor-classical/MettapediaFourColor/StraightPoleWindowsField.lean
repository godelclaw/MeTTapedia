import MettapediaFourColor.StraightPoleMultiArc
import MettapediaFourColor.LocalPortTernaryFans
import MettapediaFourColor.LocalPortTernaryTwoRuns

/-!
# Read a wheel pattern in an actual rotation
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

open Port Port.Wheel Port.Dual Parallel.Ternary.Window Fin.NatCast

def HasWindow (R : Data G) :=
  ∃ (n : ℕ) (d : G.Dart) (f : Index n → ℕ),
    G.degree d.fst = n + 5 ∧ Works f ∧ Matches f (fun i => G.degree (petal R d (-i)))

variable {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)

include geo in
omit [Finite W] in
theorem window_width {f : Index n → ℕ}
    (hit : Matches f (fun i => G.degree (petal R d (-i)))) :
    ∀ i, keeps f i = false → G.degree (petal R d (-i)) = width f i + 4 := by
  intro i h
  have eq := (hit i).resolve_left (by simpa [keeps] using h)
  have low := geo.minimum_degree (petal R d (-i))
  change G.degree (petal R d (-i)) = width f i + 4
  rw [width,ite_eq_right (by simp [h]),← eq]
  exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) low)).symm

include degree in
theorem window_route (disk : MultiDisks geo) (start : LowOpen G)
    {f : Index n → ℕ} (works : Works f)
    (hit : Matches f (fun i => G.degree (petal R d (-i)))) :
    ∃ p q, Vertex.Proper (MultiArc.graph (keeps f) R d) p ∧
      Vertex.Route (MultiArc.graph (keeps f) R d) p q ∧ Vertex.Proper G q := by
  obtain ⟨k,plan,win,seed⟩ := works
  refine multi_route geo d degree disk start plan win (window_width geo d hit) seed

theorem window_field (disk : MultiDisks geo) (start : LowOpen G)
    (hit : HasWindow R) : ∃ q, Vertex.Proper G q := by
  obtain ⟨_,d,f,h,works,read⟩ := hit
  obtain ⟨_,q,_,_,ok⟩ := window_route geo d h disk start works read
  exact ⟨q,ok⟩

end
end FourColor.Augment.Local.Straight.Surround
