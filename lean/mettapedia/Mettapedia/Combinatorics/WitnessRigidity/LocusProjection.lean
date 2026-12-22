import Mettapedia.Combinatorics.WitnessRigidity.LocusHybrid
import Mettapedia.Combinatorics.WitnessRigidity.LocusBounds

/-!
# A linear lower bound on measurements of the homogeneous selector block

In the notation of the ternary projection problem, k counts witness
trits and r counts linear readings that detect zero on the designated
quadratic block. All input and witness cross terms are permitted.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Locus
open scoped Classical
open Finset Module


theorem projected (m k s r : ℕ) :
    let K := ZMod 3
    let X := Fin m → K
    let W := Fin k → K
    let Z := X × X × W
    let Y := Fin s → K
    ∀ (o : Y) (L : Z →ₗ[K] Y) (Q : Z →ₗ[K] Z →ₗ[K] Y)
      (J : Y →ₗ[K] (Fin r → K)),
      (∀ d : X, J (Q (d,0,0) (d,0,0)) = 0 → Q (d,0,0) (d,0,0) = 0) →
      (∀ t x : X, (∀ i, t i = 0 → x i = 0) ↔
        ∃ w : W, o + L (t,x,w) + Q (t,x,w) (t,x,w) = 0) →
      (2^m ≤ 3^k * ∑ i ∈ range (2*r+1), m.choose i) ∧ (0 < m → 2*k ≤ m → m < 62*r) := by
  intro K X W Z Y o L Q J see h
  have t : Sees Q (graph 0 0) J := by
    intro x
    simpa [graph,direction] using! see x
  have v := Exact.slice (show Exact o L Q from h) 0 0 J t
  have w : 2^m ≤ 3^k * cost (Bit (Fin m)) (2*r) := by
    simpa only [W,K,F,Fintype.card_fin,Fintype.card_fun,ZMod.card] using v
  exact ⟨by simpa only [binary_cost,Fintype.card_fin] using w, fun a b => half a b w⟩

theorem extended (m k s r : ℕ) :
    let K := ZMod 3
    let X := Fin m → K
    let W := Fin k → K
    let Z := X × X × W
    let Y := Fin s → K
    ∀ (o : Y) (L : Z →ₗ[K] Y) (Q : Z →ₗ[K] Z →ₗ[K] Y)
      (J : Y →ₗ[K] (Fin r → K)),
      (∀ (d : X) (w : W), J (Q (d,0,w) (d,0,w)) = 0 → Q (d,0,w) (d,0,w) = 0) →
      (∀ t x : X, (∀ i, t i = 0 → x i = 0) ↔
        ∃ w : W, o + L (t,x,w) + Q (t,x,w) (t,x,w) = 0) →
      (2^m ≤ cost (mixed (Fin m) (Fin k)) (2*r)) ∧ (0 < m → 2*k ≤ m → m < 8*r) := by
  intro K X W Z Y o L Q J see h
  have z : Exact o L Q := h
  have w := z.free 0 J (fun d v => by simpa [direction] using! see d v)
  rw [Fintype.card_fin] at w
  exact ⟨w,fun a b => free_half a b w⟩

end Mettapedia.Combinatorics.WitnessRigidity.Locus
