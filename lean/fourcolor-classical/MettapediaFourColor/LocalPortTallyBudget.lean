import MettapediaFourColor.LocalPortTallySum
import MettapediaFourColor.LocalPortTallyRimBound

/-!
# The Euler budget makes all six inequalities exact
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}

variable [Fintype W]


structure Law (G : SimpleGraph W) [G.LocallyFinite] (R : Data G) (x : W)
    (z : Fin 5 → W) (S : Finset (W → Ink)) : Prop extends Locked G x z S where
  geo : WheelGeometricDomain.Data R
  con : G.Connected
  five : G.degree x = 5
  euler : Nat.card G.Dart + 12 = 6 * Fintype.card W

def Shares (G : SimpleGraph W) (x : W) (p : W → Ink) (a b c d : Ink) :=
  weight G x p a = edges G x p a b + edges G x p a c + edges G x p a d ∧
  weight G x p b = edges G x p a b + edges G x p b c + edges G x p b d ∧
  weight G x p c = edges G x p a c + edges G x p b c + edges G x p c d ∧
  weight G x p d = edges G x p a d + edges G x p b d + edges G x p c d

theorem weights (h : Names a b c d) (ok : Vertex.Proper (holeAt G x) p) : Shares G x p a b c d := by
  refine ⟨outgoing h ok,?_,?_,?_⟩
  · rw [outgoing h.bacd ok,reversible G x p b a]
  · rw [outgoing h.acbd.bacd ok,reversible G x p c a,reversible G x p c b]
  rw [outgoing h.adbc.bacd ok,reversible G x p d a,reversible G x p d b,reversible G x p d c]

def Exact (G : SimpleGraph W) (x : W) (p : W → Ink) (a b c d : Ink) (k : ℕ) :=
  width x p a + width x p b + hidden G x p c d = edges G x p a b + (k + hidden G x p a b)

structure Tight (G : SimpleGraph W) (x : W) (p : W → Ink) (a b c d : Ink) : Prop where
  ac2 : exposed G x p a c = 2
  ad2 : exposed G x p a d = 2
  ab : Exact G x p a b c d 1
  ac : Exact G x p a c b d 2
  ad : Exact G x p a d b c 2
  bc : Exact G x p b c a d 1
  bd : Exact G x p b d a c 1
  cd : Exact G x p c d a b 1

variable [G.LocallyFinite] {R : Data G}

/-- There are eight visible components at most. Each unused slot
would violate Euler after summing over all six colour pairs. -/
theorem tight (l : Law G R x z S) (hp : p ∈ S) (m : Readout p z a b c d) :
    Tight G x p a b c d := by
  have n := m.toNames
  have ok := l.closed.good _ hp
  have ab := charge l.geo l.con ok n
  have ac := charge l.geo l.con ok n.acbd
  have ad := charge l.geo l.con ok n.adbc
  have bc := charge l.geo l.con ok n.bcad
  have bd := charge l.geo l.con ok n.bdac
  have cd := charge l.geo l.con ok n.cdab
  obtain ⟨r,s,t,u,v,y⟩ := eight l.toLocked hp m
  have q := totals n x p
  have k := darts n G x p
  rw [l.five] at k
  have e := l.euler
  obtain ⟨h,i,j,f⟩ := weights n ok
  have eq :
      exposed G x p a c = 2 ∧ exposed G x p a d = 2 ∧
      Exact G x p a b c d 1 ∧ Exact G x p a c b d 2 ∧ Exact G x p a d b c 2 ∧
      Exact G x p b c a d 1 ∧ Exact G x p b d a c 1 ∧ Exact G x p c d a b 1 := by
    unfold Exact
    omega
  obtain ⟨a,b,c,d,i,j,h,k⟩ := eq
  exact ⟨a,b,c,d,i,j,h,k⟩

end
end FourColor.Augment.Local.Port.Vertex.Tally
