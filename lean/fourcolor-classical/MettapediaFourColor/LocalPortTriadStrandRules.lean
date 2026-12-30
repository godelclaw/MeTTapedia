import MettapediaFourColor.LocalPortTriadStrandPart

/-!
# The four joint constraints for a two-component choice
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Gram
namespace Strand
variable {W : Type} {G : SimpleGraph W} {i j k : W} {s t : Spot G}
  {a b c : W → W → Trit} {U V : Spot G → Prop}


def merge (a b c : W → W → Trit) (U V : Spot G → Prop) (i j : W) :=
  b i j + part a U i j + part c V i j

theorem merge_symm (x : ∀ i j, a i j = a j i) (y : ∀ i j, b i j = b j i)
    (z : ∀ i j, c i j = c j i) (U V : Spot G → Prop) (i j) :
    merge a b c U V i j = merge a b c U V j i := by
  simp only [merge,part_symm x U i j,part_symm z V i j,y i j]

theorem merge_sum (l : Whole a U) (r : Whole c V)
    (x : Conserves G a) (y : Conserves G b) (z : Conserves G c) :
    Conserves G (merge a b c U V) := by
  intro i j k d e f
  unfold merge
  linear_combination (l.sum x d e f) + y d e f + (r.sum z d e f)

theorem merge_read (l : Whole a U) (r : Whole c V) (t : Spot G) :
    Gram.sample t (merge a b c U V) =
      Gram.sample t b + keep (U t) (Gram.sample t a) + keep (V t) (Gram.sample t c) := by
  rw [← l.read, ← r.read]
  unfold Gram.sample orientation merge
  ring

structure Resolved (a b c : W → W → Trit) (U V : Spot G → Prop) : Prop where
  left : Whole a U
  right : Whole c V
  hole : ∀ t, Gram.sample t b = 0 → U t ∨ V t
  sends : ∀ t, Gram.sample t b + Gram.sample t a = 0 → U t → V t
  returns : ∀ t, Gram.sample t b + Gram.sample t c = 0 → V t → U t
  clash : ∀ t, Gram.sample t b + Gram.sample t a + Gram.sample t c = 0 → U t → V t → False

theorem at_site (l r : Prop) (x y z : Trit) :
    y + keep l x + keep r z ≠ 0 ↔
      (y = 0 → l ∨ r) ∧ (y + x = 0 → l → r) ∧ (y + z = 0 → r → l) ∧
        (y + x + z = 0 → l → r → False) := by
  by_cases h : l <;> by_cases k : r <;> simp [keep,h,k]

theorem exact_rules : Resolved a b c U V ↔
    Whole a U ∧ Whole c V ∧ Regular G (merge a b c U V) := by
  constructor
  · intro h
    refine ⟨h.left,h.right,?_⟩
    intro i j k d e f
    let t : Spot G := ⟨i,j,k,d,e,f⟩
    change Gram.sample t _ ≠ 0
    rw [merge_read h.left h.right, at_site]
    exact ⟨h.hole t,h.sends t,h.returns t,h.clash t⟩
  · rintro ⟨l,r,h⟩
    have q (t : Spot G) : Gram.sample t b + keep (U t) (Gram.sample t a) +
        keep (V t) (Gram.sample t c) ≠ 0 := by
      rw [← merge_read l r]
      exact h t.ij t.jk t.ki
    simp_rw [at_site] at q
    exact ⟨l,r,fun t => (q t).1,fun t => (q t).2.1,fun t => (q t).2.2.1,
      fun t => (q t).2.2.2⟩

end Strand

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
