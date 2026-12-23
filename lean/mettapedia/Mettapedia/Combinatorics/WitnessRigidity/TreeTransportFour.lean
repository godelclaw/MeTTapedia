import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportFamily

/-!
# Four-point costs and the exact criterion for adding them

We allow zero distances between different points. The axiom used here
is the one from the finite tree metric characterization.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {X I : Type*}

def Four (d : X → X → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
  ∀ x y u v, d x y + d u v ≤ max (d x u + d y v) (d x v + d y u)

def Ultra (d : X → X → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
  ∀ x y z, d x z ≤ max (d x y) (d y z)

variable {d e : X → X → ℝ}

theorem Ultra.four (h : Ultra d) : Four d := by
  refine ⟨h.1,h.2.1,?_⟩
  intro x y u v
  have ha := h.2.2 x u y
  have hb := h.2.2 x v y
  have hc := h.2.2 u x v
  have hd := h.2.2 u y v
  rw [h.2.1 u y] at ha hd
  rw [h.2.1 v y] at hb
  rw [h.2.1 u x] at hc
  rcases le_max_iff.mp ha with ha | ha <;>
    rcases le_max_iff.mp hb with hb | hb <;>
    rcases le_max_iff.mp hc with hc | hc <;>
    rcases le_max_iff.mp hd with hd | hd <;>
    rw [le_max_iff] <;> by_contra! bad <;> linarith

theorem Four.tie (h : Four d) {x y u v : X} (hp : Prefers d x y u v) :
    d x v + d u y = d x u + d y v := by
  have hx := h.2.2 x v u y
  have hy := h.2.2 x u y v
  rw [h.2.1 v y,h.2.1 v u] at hx
  rw [h.2.1 u y] at hy
  rw [h.2.1 u y] at hx
  rw [Prefers,h.2.1 u y] at hp
  rw [h.2.1 u y]
  rcases le_max_iff.mp hx with a|a <;> rcases le_max_iff.mp hy with b|b <;> linarith

theorem coherent_add (hd : Four d) (he : Four e) (h : Aligned d e) :
    Four (d + e) := by
  refine ⟨fun x => by simp [hd.1,he.1], fun x y => by
    simp only [Pi.add_apply,hd.2.1 x y,he.2.1 x y], ?_⟩
  intro x y u v
  simp only [Pi.add_apply]
  have h₁ := hd.2.2 x y u v
  have h₂ := he.2.2 x y u v
  have h₃ := h x u y v
  have h₄ := h x v y u
  simp only [Prefers] at h₃ h₄
  rw [le_max_iff]
  by_contra! hbad
  rcases le_max_iff.mp h₁ with ha|ha <;> rcases le_max_iff.mp h₂ with hb|hb
  · linarith
  · exact h₄ (by linarith) (by linarith)
  · exact h₃ (by linarith) (by linarith)
  · linarith

theorem four_add_iff (hd : Four d) (he : Four e) :
    Four (d + e) ↔ Aligned d e := by
  refine ⟨?_,coherent_add hd he⟩
  intro h x y u v a b
  have h₁ := hd.tie a
  have h₂ := he.tie b
  have hh := h.2.2 x u y v
  rw [he.2.1 v y] at h₂
  rw [Prefers,hd.2.1 u y] at a
  rw [Prefers,he.2.1 u y] at b
  rw [hd.2.1 u y] at h₁
  simp only [Pi.add_apply, hd.2.1 u y, he.2.1 u y] at hh
  rcases le_max_iff.mp hh with k|k <;> linarith


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
