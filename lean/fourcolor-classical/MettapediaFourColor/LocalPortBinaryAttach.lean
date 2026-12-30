import MettapediaFourColor.LocalPortBinarySpare
import MettapediaFourColor.LocalPortRimStep

/-!
# One restored site in a fixed exterior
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

abbrev holeAt (G : SimpleGraph W) (x : W) := RimStep.remove G x

theorem sub (G : SimpleGraph W) (x : W) : holeAt G x ≤ G :=
  fun _ _ e => e.2.2

theorem swap (G : SimpleGraph W) (x y : W) : holeAt (holeAt G x) y = holeAt (holeAt G y) x := by
  ext i j
  change (i ≠ y ∧ j ≠ y ∧ i ≠ x ∧ j ≠ x ∧ G.Adj i j) ↔
    (i ≠ x ∧ j ≠ x ∧ i ≠ y ∧ j ≠ y ∧ G.Adj i j)
  tauto

def avoid (G : SimpleGraph W) (x : W) (p : W → Ink) (a : Ink) :=
  ∀ i, G.Adj x i → a ≠ p i

theorem attach (ok : Vertex.Proper (holeAt G x) p) :
    Vertex.Proper G p ↔ avoid G x p (p x) := by
  refine ⟨fun h _ e => h e,?_⟩
  intro allowed i j ij
  by_cases a : i = x
  · subst i
    exact allowed j ij
  by_cases b : j = x
  · subst j
    exact (allowed i ij.symm).symm
  exact ok ⟨a,b,ij⟩

theorem place [DecidableEq W] (ok : Vertex.Proper (holeAt G x) p) (a : Ink) :
    Vertex.Proper G (Function.update p x a) ↔ avoid G x p a := by
  have good := Vertex.route_proper ok (Moment.isolated (G := G) (I := (· = x)) (u := x) rfl p a)
  rw [attach good,Function.update_self]
  unfold avoid
  exact forall_congr' fun i => forall_congr' fun e => by rw [Function.update_of_ne e.ne.symm]

attribute [local instance] Classical.propDecidable
variable [Finite W]

theorem integrate (cl : Moment.Closed (holeAt G x) S) (f : (W → Ink) → ℤ)
    (inv : ∀ p : W → Ink, ∀ q : W → Ink, (∀ i, i ≠ x → q i = p i) → f q = f p) :
    (∑ p ∈ S, ∑ a, if avoid G x p a then f p else 0) = 4 * ∑ q ∈ keep G S, f q := by
  classical
  rw [sum_keep,← sum_site (G := G) (I := (· = x)) cl (x := x) rfl]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun a _ => ?_
  have eq := inv p (Function.update p x a) fun _ e => Function.update_of_ne e a p
  simp only [place (cl.good p hp),eq]

variable {u : ℤ}

theorem one (cl : Moment.Closed (holeAt G x) S) (m : Profile S z u)
    (b : Bool) (atRim : ∀ p ∈ S, ∀ c, avoid G x p c ↔ arc b (p ∘ z) c) :
    2 * ((keep G S).card : ℤ) = 5 * u := by
  have h := integrate cl (fun _ => 1) (fun _ _ _ => rfl)
  have e := m.slots b
  rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl
    (fun c _ => if_congr (atRim p hp c) rfl rfl))] at h
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  rw [e] at h
  omega

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
