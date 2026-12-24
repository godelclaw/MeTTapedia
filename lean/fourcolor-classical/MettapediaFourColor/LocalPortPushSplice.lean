import MettapediaFourColor.LocalPortPushCut
import MettapediaFourColor.LocalPortPushReturn

/-!
# Joining the input and output of a single exchange

Use the opening on the same pair of pentagons as in the
four-port obstruction. A one-face cut fails. A six-face cut
works with one common relabelling of the second field.
-/
namespace FourColor.Augment.Local.ReturnMap.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor Slots Port Dual Dual.Moment
open Turn (dual off coherent)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private def rows : Fin 2 → ℕ :=
  ![0x9ede769f6d9b6ded9b6ed7ade79e76e679dee5ee6ddb66ed6f69e77b67ad6db6ed9e779ef39ce7,
    0x9ede769f6d9b6db9de7b96edb6de76e679dee5ee6ddb66ed6f6db66e77ad6db6eddb66def398b6]
private def tag := index (N := 52)
  0x820820820820800000000020000820820820820820820820820000000820820820000020c2040
private def depth := six (N := 52)
  0x1c82592982d03c614824731a28b75b71731639435519115348410d0ce7de80108308f041000000
private def row (t : Fin 2) := swatch (N := 52) (rows t)

def p (i : Fin 28) : Ink := tone (0x865f2c1d1e8e34 >>> (2*i.val))
def q (i : Fin 28) : Ink := tone (0x875f2c191ece24 >>> (2*i.val))
def cut (i : Fin 28) : Prop := Nat.testBit 0x77 i.val = true
instance (i) : Decidable (cut i) := by unfold cut; infer_instance

def align : Ink ≃ Ink where
  toFun x := if x = 0 then purple else if x = blue then 0 else if x = red then blue else red
  invFun x := if x = 0 then blue else if x = blue then red else if x = red then purple else 0
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def ReadsAt (r : Fin 28 → Ink) (h : Sym2 V → Ink) :=
  ∀ i, Interior 1 3 i → ∀ t,
    h s(i,chart.port i t) = r (label (i,t)) + r (label (chart.flip (i,t)))

theorem exchange : ReadsAt p (duet (M 0) (M 1)) ∧ ∃ h,
    Port.Change graph 1 3 (duet (M 0) (M 1)) h blue 0 ∧ ReadsAt q h := by
  have display : Shows chart 1 3 (duet (M 0) (M 1)) (row 0) := by
    apply Port.initial (valid 0) (valid 1)
    decide +kernel
  have parts : Port.Partition chart 1 3 (row 0) blue tag depth := by
    unfold Port.Partition
    decide +kernel
  have step : Update 1 3 (row 0) (row 1) blue 0 tag := by
    unfold Update
    decide +kernel
  have m := turn_change (entry (paired.flow geometry).toSingle)
    (show blue ≠ 0 by decide) (show Interior (1 : V) 3 0 by decide)
  have last := parts.read display m step
  have a : ∀ i, Interior 1 3 i → ∀ t, row 0 i t =
      p (label (i,t)) + p (label (chart.flip (i,t))) := by decide +kernel
  have b : ∀ i, Interior 1 3 i → ∀ t, row 1 i t =
      q (label (i,t)) + q (label (chart.flip (i,t))) := by decide +kernel
  exact ⟨fun i h t => (display i h t).trans (a i h t),_,m,
    fun i h t => (last i h t).trans (b i h t)⟩

theorem gaps : Defect dual 0 3 p ∧ Defect dual 3 0 q := by
  have all : ∀ d, p (label d) = p (label (chart.flip d)) ∨
      q (label d) = q (label (chart.flip d)) →
      (label d = 0 ∧ label (chart.flip d) = 3) ∨
      (label d = 3 ∧ label (chart.flip d) = 0) := by decide +kernel
  refine ⟨⟨by decide +kernel,?_⟩,⟨by decide +kernel,?_⟩⟩
  · rintro i j ⟨d,rfl,rfl⟩ h
    exact all d (.inl h)
  rintro i j ⟨d,rfl,rfl⟩ h
  exact (all d (.inr h)).symm

theorem singleton : Push.Block (Push.Table dual p q (· = 0)) := by
  have hit : ∀ b : Ink, ∃ d, label d = 0 ∧ p (label (chart.flip d)) = b := by decide +kernel
  refine ⟨{0},Finset.univ,by decide +kernel,?_⟩
  intro a ha b _
  obtain ⟨d,h,k⟩ := hit b
  have a0 := Finset.mem_singleton.mp ha
  exact ⟨_,_,h,fun r => off d (h.trans r.symm),⟨d,rfl,rfl⟩,
    by rw [h,a0]; decide +kernel,k⟩

theorem fits : ¬Push.Block (Push.Table dual p q cut) := by
  have free : ∀ d, cut (label d) → ¬cut (label (chart.flip d)) →
      align (q (label d)) ≠ p (label (chart.flip d)) := by decide +kernel
  apply (Push.align _).mp
  refine ⟨align,?_⟩
  rintro a ⟨i,j,m,n,⟨d,rfl,rfl⟩,rfl,h⟩
  exact free d m n h.symm

theorem repaired : ∃ σ, Vertex.Proper dual (Push.splice cut p q σ) :=
  (Push.cut_iff gaps.1 gaps.2 (by decide +kernel) (by decide +kernel)).mpr fits

theorem one_exchange :
    (ReadsAt p (duet (M 0) (M 1)) ∧ ∃ h,
      Port.Change graph 1 3 (duet (M 0) (M 1)) h blue 0 ∧ ReadsAt q h) ∧
    (∃ σ, Vertex.Proper dual (Push.splice cut p q σ)) ∧ TaitColorable graph := by
  obtain ⟨σ,proper⟩ := repaired
  exact ⟨exchange,⟨σ,proper⟩,chart.paint_faces label coherent off spherical geometry proper⟩

end FourColor.Augment.Local.ReturnMap.Seam
