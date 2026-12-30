import MettapediaFourColor.LocalPortBinaryRestock

/-!
# Measuring the single-edge overlap in a fixed class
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

attribute [local instance] Classical.propDecidable

theorem integrate_mul [Finite W] (cl : Moment.Closed (holeAt G x) S)
    (f : (W → Ink) → ℤ)
    (inv : ∀ p : W → Ink, ∀ q : W → Ink, (∀ i, i ≠ x → q i = p i) → f q = f p) :
    (∑ p ∈ S, (∑ a, if avoid G x p a then (1:ℤ) else 0) * f p) =
      4 * ∑ q ∈ keep G S, f q := by
  simpa only [Finset.sum_mul, ite_mul, one_mul,zero_mul] using integrate cl f inv

theorem invariant (p q : W → Ink) (eq : ∀ i, i ≠ x → q i = p i) :
    Vertex.Proper (holeAt G x) q ↔ Vertex.Proper (holeAt G x) p := by
  unfold Vertex.Proper
  constructor <;> intro ok i j h
  · rw [← eq _ h.1, ← eq _ h.2.1]
    exact ok h
  rw [eq _ h.1,eq _ h.2.1]
  exact ok h

def joint (G : SimpleGraph W) (x y : W) (S : Finset (W → Ink)) :=
  keep (holeAt G x) (keep (holeAt G y) S)

theorem joint_iff : p ∈ joint G x y S ↔
    p ∈ S ∧ Vertex.Proper (holeAt G y) p ∧ Vertex.Proper (holeAt G x) p := by
  simp only [joint,mem,and_assoc]

theorem joint_defect (e : G.Adj x y) (miss : ∀ q ∈ S, ¬ Vertex.Proper G q) :
    p ∈ joint G x y S ↔ p ∈ S ∧ Defect G x y p := by
  rw [joint_iff]
  refine and_congr_right fun hp => ⟨?_,?_⟩
  · rintro ⟨a,b⟩
    have d : ∀ ⦃i j⦄, G.Adj i j → p i = p j → (i=x ∧ j=y) ∨ (i=y ∧ j=x) := by
      intro i j ij eq
      have l : ¬ (i ≠ y ∧ j ≠ y) := fun h => a ⟨h.1,h.2,ij⟩ eq
      have r : ¬ (i ≠ x ∧ j ≠ x) := fun h => b ⟨h.1,h.2,ij⟩ eq
      have := e.ne
      grind
    refine ⟨?_,d⟩
    by_contra v
    apply miss _ hp
    intro i j ij eq
    rcases d ij eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact v eq
    exact v eq.symm
  intro d
  constructor <;> intro i j ij eq <;> rcases d.2 ij.2.2 eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ij.2.1 rfl
  · exact ij.1 rfl
  · exact ij.1 rfl
  exact ij.2.1 rfl

variable (f : PairPatch G x y z) [Finite W] {u : ℤ}

include f in
theorem PairPatch.both (cl : Moment.Closed (away2 G x y) S) (m : Profile S z u) :
    8 * ((joint G x y S).card : ℤ) = 3 * u := by
  let charge (p : W → Ink) := arcFee true (Six.signature (p ∘ z))
  have a := integrate_mul (G := holeAt G y) cl
    (fun p => if Vertex.Proper (holeAt G x) p then 1 else 0)
    (fun p q h => if_congr (invariant p q h) rfl rfl)
  have xfee (p) (hp : p ∈ S) :
      (∑ a, if avoid (holeAt G y) x p a then (1:ℤ) else 0) = charge p := by
    simp only [f.first]
    exact measure_arc true (m.ok _ hp)
  rw [Finset.sum_congr rfl fun p hp => congrArg (· * _) (xfee p hp)] at a
  simp only [mul_ite,mul_one,mul_zero,← sum_keep,Finset.sum_const,nsmul_eq_mul] at a
  rw [away2,swap] at cl
  have b := integrate_mul (G := holeAt G x) cl charge (fun p q h => by
    have eq : q ∘ z = p ∘ z := funext fun i => h _ (f.free i).2
    unfold charge
    rw [eq])
  have yfee (p) (hp : p ∈ S) :
      (∑ a, if avoid (holeAt G x) y p a then (1:ℤ) else 0) =
        arcFee false (Six.signature (p ∘ z)) := by
    simp only [f.second]
    exact measure_arc false (m.ok _ hp)
  rw [Finset.sum_congr rfl fun p hp => congrArg (· * charge p) (yfee p hp)] at b
  have r := m.read (fun k => arcFee false k * arcFee true k)
  rw [show average (fun k => arcFee false k * arcFee true k) = 6 by decide +kernel] at r
  change _ = 4 * ((joint G x y S).card : ℤ) at a
  rw [a] at b
  unfold charge at b
  rw [r] at b
  omega

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
