import MettapediaFourColor.LocalPortTriadCollision

/-!
# Weighted ternary edge labels on the whole triangulation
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
  {I : Type} [Fintype I] {F : I → W → W → Trit} {c : I → Trit} {f : W → W → Trit}

def Conserves (G : SimpleGraph W) (f : W → W → Trit) :=
  ∀ ⦃i j k⦄, G.Adj i j → G.Adj j k → G.Adj k i → f i j + f j k + f k i = 0

def orientation (f : W → W → Trit) (u v w : W) := f u v - f v w

def combine (F : I → W → W → Trit) (c : I → Trit) (i j : W) :=
  ∑ s, c s * F s i j

def Regular (G : SimpleGraph W) (f : W → W → Trit) :=
  ∀ ⦃i j k⦄, G.Adj i j → G.Adj j k → G.Adj k i → orientation f i j k ≠ 0

def decode (f : W → W → Trit) (i j : W) := dye (f i j)

theorem weighted (hf : ∀ s, Conserves G (F s)) (c : I → Trit) :
    Conserves G (combine F c) := by
  intro i j k a b d
  unfold combine
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun s _ => by
    rw [← mul_add,← mul_add,hf s a b d,mul_zero]

theorem weighted_spin (F : I → W → W → Trit) (c : I → Trit) (u v w : W) :
    orientation (combine F c) u v w = ∑ s, c s * orientation (F s) u v w := by
  unfold orientation combine
  rw [← Finset.sum_sub_distrib]
  simp only [mul_sub]

theorem reflect (e : ∀ s i j, F s i j = F s j i) (c : I → Trit) (i j : W) :
    combine F c i j = combine F c j i :=
  Finset.sum_congr rfl fun s _ => congrArg (c s * ·) (e s i j)

theorem reads (h : Conserves G f) : Integrable G (decode f) ↔ Regular G f := by
  constructor
  · intro a i j k u v w
    exact (trace _ _ _ (h u v w)).mp (a u v w)
  · intro a i j k u v w
    exact (trace _ _ _ (h u v w)).mpr (a u v w)

theorem necessary {b : W → Ink} (h : Conserves G f)
    (r : ∀ ⦃i j⦄, G.Adj i j → b i + b j = decode f i j) : Regular G f := by
  apply (reads h).mp
  intro i j k a m n
  rw [← r a,← r m,← r n]
  exact (show ∀ x y z : Ink, x + y + (y + z + (z + x)) = 0 by decide +kernel) _ _ _


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
