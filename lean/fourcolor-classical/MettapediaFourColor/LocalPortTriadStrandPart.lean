import MettapediaFourColor.LocalPortTriadMoments
import MettapediaFourColor.LocalPortTriadFrame

/-!
# Selecting whole components along the nonzero edges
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

def side (t : Spot G) (i j : W) := i ≠ j ∧ hit i t.i t.j t.k ∧ hit j t.i t.j t.k

theorem side.ij (t : Spot G) : side t t.i t.j :=
  ⟨t.ij.ne,.inl rfl,.inr (.inl rfl)⟩

theorem side.jk (t : Spot G) : side t t.j t.k :=
  ⟨t.jk.ne,.inr (.inl rfl),.inr (.inr rfl)⟩

theorem side.ki (t : Spot G) : side t t.k t.i :=
  ⟨t.ki.ne,.inr (.inr rfl),.inl rfl⟩

theorem side.turn (e : side t i j) : side t j i := ⟨e.1.symm,e.2.2,e.2.1⟩

def Joined (a : W → W → Trit) (s t : Spot G) : Prop :=
  ∃ i j, side s i j ∧ side t i j ∧ a i j ≠ 0

def Whole (a : W → W → Trit) (U : Spot G → Prop) : Prop :=
  ∀ ⦃s t⦄, Joined a s t → U s → U t

def part (a : W → W → Trit) (U : Spot G → Prop) (i j : W) :=
  if ∃ t, U t ∧ side t i j then a i j else 0

theorem part_symm (e : ∀ i j, a i j = a j i) (U : Spot G → Prop) (i j) :
    part a U i j = part a U j i := by
  have v : (∃ t, U t ∧ side t i j) ↔ ∃ t, U t ∧ side t j i :=
    ⟨fun ⟨t,x,y⟩ => ⟨t,x,y.turn⟩,fun ⟨t,x,y⟩ => ⟨t,x,y.turn⟩⟩
  simp only [part,v,e i j]

def keep (p : Prop) (x : Trit) := if p then x else 0

theorem Whole.apply (h : Whole a U) (d : side t i j) :
    part a U i j = keep (U t) (a i j) := by
  unfold keep part
  by_cases q : a i j = 0
  · simp [q]
  have v : (∃ s, U s ∧ side s i j) ↔ U t :=
    ⟨fun ⟨s,u,w⟩ => h ⟨i,j,w,d,q⟩ u,fun u => ⟨t,u,d⟩⟩
  simp only [v]

theorem Whole.sum (h : Whole a U) (e : Conserves G a) : Conserves G (part a U) := by
  intro i j k l m n
  let t : Spot G := ⟨i,j,k,l,m,n⟩
  rw [h.apply (side.ij t), h.apply (side.jk t), h.apply (side.ki t)]
  by_cases q : U t <;> simp [keep,q,e t.ij t.jk t.ki]

theorem Whole.read (h : Whole a U) (t : Spot G) :
    Gram.sample t (part a U) = keep (U t) (Gram.sample t a) := by
  unfold Gram.sample orientation
  rw [h.apply (side.ij t),h.apply (side.jk t)]
  by_cases q : U t <;> simp [keep,q]

end Strand

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
