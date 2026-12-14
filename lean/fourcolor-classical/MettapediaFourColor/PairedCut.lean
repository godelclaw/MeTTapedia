import MettapediaFourColor.PairedSigns
import MettapediaFourColor.HeawoodAssembly

/-!
# Components and bridges in the graph of tips

The endpoints of a base edge receive opposite turns. In a sum over a
region only tip edges crossing its boundary and unpaired corners can
survive. A component with three single incidences forces equal signs.
A bridge in turn can force two components of the sign constraints to
agree. This gives a short obstruction even with no quota prescribed.
-/
namespace FourColor.PairedCut

open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open SphericalTurns EulerianSphere PairedSigns PairedOrientation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V E I J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)
  (base : I → R.D) (solo : J → R.D) [Fintype I] [Fintype J]

/-- End-to-end decision in the positive direction for given geometric
data. The conclusion retains both the orientation and the chart fields. -/
theorem finish (simple : Function.Injective R.endpoints)
    (partition : Function.Bijective (place R base solo)) (neg : J → Bool)
    (k : V → ℕ) (balance : ∀ v, (degree R v : K) - 2 * k v = 0)
    (enough : ∀ v, fixed R base solo neg v ≤ k v)
    (cuts : Feasible (first R base) (second R base) (fun v => k v - fixed R base solo neg v))
    (sphere : Geometry R) :
    ∃ (pick : I → V) (x : E → K) (shift : R.D → Color)
      (C : (rotationPrimalGraph R).Coloring Color),
      (∀ i, pick i = first R base i ∨ pick i = second R base i) ∧
      (∀ d, x (R.edgeOf (R.phi d)) - x (R.edgeOf d) =
        if flag R base solo neg pick partition d then -1 else 1) ∧
      ∀ d v, HeawoodAssembly.triangle R d v → C v = shift d + HeawoodAssembly.chart R x d v := by
  obtain ⟨pick,valid,_,h⟩ := supply R base solo neg partition sphere k balance enough cuts
  obtain ⟨x,t,C,names,charts⟩ := HeawoodAssembly.assemble R sphere simple h
  exact ⟨pick,x,t,C,valid,names,charts⟩

/-- Weighting by a vertex indicator gives an ordinary cut. General
weights give all linear combinations of those cuts at once. -/
theorem projection (partition : Function.Bijective (place R base solo))
    {s : R.D → K} (h : Signing R s)
    (paired : ∀ i, s (R.alpha (base i)) = -s (base i)) (w : V → K) :
    (∑ i, s (base i) * (w (first R base i) - w (second R base i))) +
    (∑ j, s (solo j) * (w (R.vertOf (solo j)) + w (R.vertOf (R.alpha (solo j))) +
      w (tip R (solo j)))) = 0 := by
  let a (d : R.D) := s d * w (R.vertOf d)
  let t (d : R.D) := s d * (w (R.vertOf d) + w (R.vertOf (R.alpha d)) + w (tip R d))
  have zero : ∑ d, a d = 0 := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset R.D) R.vertOf]
    refine Finset.sum_eq_zero fun v _ => ?_
    change (∑ d ∈ R.dartsAt v, a d) = 0
    calc
      _ = ∑ d ∈ R.dartsAt v, s d * w v := Finset.sum_congr rfl fun d hd => by
        dsimp only [a]
        rw [(Finset.mem_filter.mp hd).2]
      _ = 0 := by rw [← Finset.sum_mul,h.vertex,zero_mul]
  have localSum (d : R.D) : ∑ l, a (corner R d l) = t d := by
    have target : R.vertOf (R.phi d) = R.vertOf (R.alpha d) := R.vert_rho _
    rw [Fin.sum_univ_three]
    change a d + a (R.phi d) + a (R.phi (R.phi d)) = _
    simp only [a,t,tip,h.face,target,mul_add]
  have collapse (i : I) : t (base i) + t (R.alpha (base i)) =
      s (base i) * (w (first R base i) - w (second R base i)) := by
    simp only [t,paired,R.alpha_involutive, first, second]
    ring
  rw [← Equiv.sum_comp (Equiv.ofBijective _ partition), Fintype.sum_prod_type] at zero
  simp only [Equiv.ofBijective_apply,place,localSum,Fintype.sum_sum_type,start] at zero
  rw [← add_assoc,← Finset.sum_add_distrib] at zero
  simp_rw [collapse] at zero
  exact zero

private theorem three : ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → a+b+c = 0 →
    a = b ∧ b = c := by decide +kernel

/-- The four cut equations in the nineteen-vertex obstruction.
The geometry of this particular input is checked separately. -/
theorem obstruction (a b c d e f g : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (left : a + c + e = 0) (right : b + d + f = 0)
    (bridge : a + b + g = 0) (middle : a + b + d + e = 0) : False := by
  obtain ⟨rfl,rfl⟩ := three _ _ _ ha hc he left
  obtain ⟨rfl,rfl⟩ := three _ _ _ hb hd hf right
  obtain ⟨rfl,rfl⟩ := three _ _ _ ha hb hg bridge
  rw [left,zero_add] at middle
  exact ha middle

end
end FourColor.PairedCut
