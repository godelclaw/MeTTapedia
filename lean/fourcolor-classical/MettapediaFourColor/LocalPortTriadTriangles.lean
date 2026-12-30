import MettapediaFourColor.LocalPortTriadSpokes

/-!
# Exactly which triangles obstruct the combined edge field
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

def Integrable (G : SimpleGraph W) (f : W → W → Ink) :=
  ∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → G.Adj w u →
    f u v + (f v w + f w u) = 0

theorem clear (x : W) (p q r : W → Ink) (u v : W) :
    edge x p q r u v ≠ 0 := bright _

theorem off (t : Triple G x z p q r)
    (a : (holeAt G x).Adj u v) (b : (holeAt G x).Adj v w) (c : (holeAt G x).Adj w u) :
    edge x p q r u v + (edge x p q r v w + edge x p q r w u) = 0 ↔
      ¬ Uniform p q r u v w := by
  simp only [edge,ite_eq_right a.1,ite_eq_right b.1,ite_eq_right c.1]
  exact balanced t.left t.middle t.right a b c

theorem exact_test (g : Ring G x z) (s : Blink.Cyclic G z) (t : Triple G x z p q r) :
    Integrable G (edge x p q r) ↔ Law (holeAt G x) p q r := by
  constructor
  · intro h u v w a b c
    exact (off t a b c).mp (h a.2.2 b.2.2 c.2.2)
  intro h u v w a b c
  by_cases hu : u = x
  · subst u; exact hub g s t a b c
  by_cases hv : v = x
  · subst v
    rw [add_comm,add_assoc]
    exact hub g s t b c a
  by_cases hw : w = x
  · subst w
    rw [← add_assoc,add_comm]
    exact hub g s t c a b
  have e : (holeAt G x).Adj u v := ⟨hu,hv,a⟩
  have f : (holeAt G x).Adj v w := ⟨hv,hw,b⟩
  have k : (holeAt G x).Adj w u := ⟨hw,hu,c⟩
  exact (off t e f k).mpr (h e f k)


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
