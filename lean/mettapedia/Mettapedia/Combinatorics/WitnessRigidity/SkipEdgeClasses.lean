import Mettapedia.Combinatorics.WitnessRigidity.SkipEdgeLaw

/-!
# Classifying edges using only the actual history
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
open Finset CrossMass CrossRead SkipLaw SkipTrace
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {p q : I × I} {O : Bits I → Finset I}
variable [Fintype B] {h r e : ℕ}

def Crossed (d : B → Block I) (a c : B) (x : Bits I) (p : I × I) :=
  (Private d a x p.1 ∧ Private d c x p.2) ∨ (Private d c x p.1 ∧ Private d a x p.2)

def cuts (G : I → I → Prop) (H : Finset (I × I)) (d : B → Block I) (a c : B)
    (x : Bits I) := H.filter fun p => Crossed d a c x p ∧ Clean G x p

def lit (G : I → I → Prop) (H : Finset (I × I)) (d : B → Block I) (a c : B)
    (x : Bits I) := (cuts G H d a c x).filter fun p => (x p.1 || x p.2) = true

def clash (H : Finset (I × I)) (d : B → Block I) (a c : B) (x : Bits I) :=
  H.filter fun p => p.1 ∈ shared d a c x ∨ p.2 ∈ shared d a c x

omit [Fintype B] in
theorem Crossed.different (hp : Crossed d a c x p) :
    divided ((d a).reads x) ((d c).reads x) p.1 p.2 :=
  hp.imp (fun h => ⟨h.1.1,h.2.1⟩) (fun h => ⟨h.1.1,h.2.1⟩)

theorem cuts_released :
    cuts G H d a c x ⊆ released G H (outside d a c) x := by
  intro p hp
  obtain ⟨hu,hg,hc⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hu,?_,?_,hc⟩
  · exact hg.elim (fun h => h.1.out _) (fun h => h.1.out' _)
  · exact hg.elim (fun h => h.2.out' _) (fun h => h.2.out _)

omit [Fintype B] in
theorem private_together (h : Private d a x i) (hn : a ≠ c) :
    i ∉ (d a).reads x ∩ (d c).reads x := fun hi => hn (h.2 _ (mem_inter.mp hi).2).symm

theorem cuts_disjoint (hn : a ≠ c) :
    Disjoint (cuts G H d a c x) (clash H d a c x) := by
  apply disjoint_left.mpr
  intro p hp he
  have hh (i : I) (hu : i ∈ shared d a c x) :
      ¬ Private d a x i ∧ ¬ Private d c x i := by
    obtain ⟨hg,_⟩ := mem_sdiff.mp hu
    exact ⟨fun h => private_together h hn hg,fun h => hn (h.2 _ (mem_inter.mp hg).1)⟩
  rcases (mem_filter.mp hp).2.1 with h|h <;> rcases (mem_filter.mp he).2 with ho|ho
  · exact (hh _ ho).1 h.1
  · exact (hh _ ho).2 h.2
  · exact (hh _ ho).2 h.1
  · exact (hh _ ho).1 h.2

theorem clash_free (h : clash H d a c x = ∅)
    (hp : p ∈ released G H (outside d a c) x) (hi : Incident p i)
    (ha : i ∈ (d a).reads x) (hc : i ∈ (d c).reads x) : False := by
  obtain ⟨hu,hl,hr,_⟩ := mem_filter.mp hp
  have hh : p ∈ clash H d a c x := by
    refine mem_filter.mpr ⟨hu,?_⟩
    rcases hi with rfl|rfl
    · exact Or.inl (mem_sdiff.mpr ⟨mem_inter.mpr ⟨ha,hc⟩,hl⟩)
    · exact Or.inr (mem_sdiff.mpr ⟨mem_inter.mpr ⟨ha,hc⟩,hr⟩)
  simp [h] at hh

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
