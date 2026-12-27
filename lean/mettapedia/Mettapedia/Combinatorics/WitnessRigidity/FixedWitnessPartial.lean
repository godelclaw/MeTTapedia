import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessWidth

/-!
# Composition with unavailable alternatives
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

variable {V Y : Type*} {S : V → Y → Prop} {q : V → Y → ℝ}
  {a : V} {e : Finset V} {y : Y} {δ : ℝ}

def pair (R : W → X → Prop) (S : V → Y → Prop) (w : W × V) (x : X × Y) :=
  R w.1 x.1 ∧ S w.2 x.2

theorem Joint.product (h : Joint R p w d ε) (k : Joint S q a e δ) :
    Joint (pair R S) (tensor p q) (w,a) (d ×ˢ e) (ε + δ) := by
  obtain ⟨x,hx,t⟩ := h
  obtain ⟨y,hy,b⟩ := k
  refine ⟨(x,y),⟨hx,hy⟩,?_⟩
  rintro ⟨v,j⟩ mem ⟨hv,hj⟩ ⟨z,l⟩ ⟨hz,hl⟩
  obtain ⟨r,o⟩ := t v (mem_product.mp mem).1 hv z hz
  obtain ⟨s,u⟩ := b j (mem_product.mp mem).2 hj l hl
  refine ⟨⟨r,s⟩,?_⟩
  simp only [gap_tensor]
  linarith

/-- All shortfalls for alternatives that are available at x. The test
must check support inclusion separately. -/
def shortfalls (R : W → X → Prop) (p : W → X → ℝ) (w : W) (d : Finset W)
    (x : X) : Set ℝ :=
  {b | ∃ v ∈ d, R v x ∧ ∃ z, R w z ∧ b = gap p w v z - gap p w v x}

theorem split (hw : w ∈ d) (ha : a ∈ e) (hx : R w x) (hy : S a y)
    (h : ∀ b ∈ d ×ˢ e, Tests (pair R S) (tensor p q) (w,a) b ε (x,y)) :
    ∃ r : ℝ, (∀ v ∈ d, Tests R p w v r x) ∧ (∀ j ∈ e, Tests S q a j (ε-r) y) := by
  have law (v) (hv : v ∈ d) (rv : R v x) (z) (hz : R w z)
      (j) (hj : j ∈ e) (sj : S j y) (l) (hl : S a l) :
      R v z ∧ S j l ∧
        gap p w v z - gap p w v x + (gap q a j l - gap q a j y) ≤ ε := by
    obtain ⟨⟨r,s⟩,le⟩ := h (v,j) (mem_product.mpr ⟨hv,hj⟩) ⟨rv,sj⟩ (z,l) ⟨hz,hl⟩
    simp only [gap_tensor] at le
    exact ⟨r,s,by linarith⟩
  let L := shortfalls R p w d x
  have ne : L.Nonempty := ⟨_,w,hw,hx,x,hx,rfl⟩
  have bd (j) (hj : j ∈ e) (sj : S j y) (l) (hl : S a l) :
      ε - (gap q a j l - gap q a j y) ∈ upperBounds L := by
    rintro _ ⟨v,hv,rv,z,hz,rfl⟩
    exact le_sub_iff_add_le.mpr (law v hv rv z hz j hj sj l hl).2.2
  refine ⟨sSup L,fun v hv rv z hz => ?_,fun j hj sj l hl => ?_⟩
  · have b : BddAbove L := ⟨_,bd a ha hy y hy⟩
    have le : gap p w v z - gap p w v x ≤ sSup L :=
      le_csSup b ⟨v,hv,rv,z,hz,rfl⟩
    exact ⟨(law v hv rv z hz a ha hy y hy).1,by linarith⟩
  have le := csSup_le ne (bd j hj sj l hl)
  exact ⟨(law w hw hx x hx j hj sj l hl).2.1,by linarith⟩

theorem joint_product_iff (hw : w ∈ d) (ha : a ∈ e) :
    Joint (pair R S) (tensor p q) (w,a) (d ×ˢ e) ε ↔
      ∃ r : ℝ, Joint R p w d r ∧ Joint S q a e (ε-r) := by
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,h⟩
    obtain ⟨r,t,b⟩ := split hw ha hx hy h
    exact ⟨r,⟨x,hx,t⟩,⟨y,hy,b⟩⟩
  rintro ⟨r,h,k⟩
  simpa using h.product k

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
