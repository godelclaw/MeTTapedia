import MettapediaFourColor.LocalPortBinaryItinerary

/-!
# One common scale on a connected group of pentagons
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

namespace Restore
variable {K G : SimpleGraph W} {S T : Finset (W → Ink)} {z : Fin 6 → W} {w : Word 6}
  {x y t : W} {I : W → Prop}

open Wheel Wheel.Parallel Vertex.Exchange Vertex.Exchange.Star.Double
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast

variable [G.LocallyFinite] {R : Data G} [Finite W] (geo : WheelGeometricDomain.Data R)

variable (cuts : Cuts R)

def census (G : SimpleGraph W) [G.LocallyFinite] (S : Finset (W → Ink)) (x : W)
    (k : ℤ) := ∀ u, ReflTransGen (Touch G) x u →
  volume S (holeAt G u) = 20 * k ∧
  ∀ v, Touch G u v →
    Nonempty (Passage G S u v) ∧ Balance G u v S k ∧
    ∀ t, G.Adj u t → G.Adj v t → G.degree t = 5 →
      volume S (holeAt (away2 G u v) t) = 464 * k

include geo cuts

/-- Re-expose a pair at every contact of a connected group.
The common factor is positive from just one starting colouring. -/
theorem Sealed.scale (h : Sealed G S) (a : Touch G x y) (start : Vertex.Proper (away2 G x y) p)
    (hp : p ∈ S) : ∃ k : ℤ, 0 < k ∧ census G S x k := by
  obtain ⟨k,B⟩ := (h.transport geo cuts a).2
  have pos : 0 < volume S (away2 G x y) := by
    unfold volume
    have e : 0 < (keep (away2 G x y) S).card := Finset.card_pos.mpr ⟨_,mem.mpr ⟨hp,start⟩⟩
    omega
  rw [B.pairs] at pos
  refine ⟨k,by omega,?_⟩
  intro u path
  obtain ⟨map,_⟩ := h.chain geo cuts path
  have sz : volume S (holeAt G u) = 20 * k := by
    have eq := Fintype.card_congr map
    simp only [Pocket,Fintype.card_coe] at eq
    rw [volume,← eq]
    exact B.singles
  refine ⟨sz,?_⟩
  intro v edge
  obtain ⟨pass,d,b⟩ := h.transport geo cuts edge
  have eq := b.singles.symm.trans sz
  rw [show d = k by omega] at b
  refine ⟨pass,b,?_⟩
  intro t l r s
  obtain ⟨j,f,n⟩ := h.corner geo cuts edge l r s
  rwa [f.unique b] at n

/-- The family contains exactly the assignments reached from p
by the stated moves. An escape must end at one complete witness. -/
theorem alternatives (a : Touch G x y) (start : Vertex.Proper (away2 G x y) p) :
    (∃ q, Journey G p q ∧ Vertex.Proper G q) ∨
    ∃ S : Finset (W → Ink), (∀ q, q ∈ S ↔ Journey G p q) ∧
      Sealed G S ∧ ∃ k : ℤ, 0 < k ∧ census G S x k := by
  refine or_iff_not_imp_left.mpr fun miss => ?_
  obtain ⟨S,h,e⟩ := journey_family p miss
  exact ⟨S,e,h,h.scale geo cuts a start ((e p).mpr .refl)⟩

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
