import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadStar

/-!
# Summing the mask test over all induced color classes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]
variable {D : B → Finset I} {a c : B}
variable [Fintype B]
variable {x : Bits I} {d : B → Block I} {side : I → Bool} {t : Bool}
variable {C : Type*} {pal : C → Finset (I × I)} {ℓ : ℕ}
variable [Fintype C] {paint : I × I → C}

def palette (G : I → I → Prop) (paint : I × I → C) (k : C) :=
  (arcs G).filter fun p => paint p = k

omit [Fintype B] in
theorem painted (G : I → I → Prop) (paint : I × I → C) (P : I × I → Prop) [DecidablePred P] :
    (∑ k, ((palette G paint k).filter P).card) = ((arcs G).filter P).card := by
  have he (k : C) : (palette G paint k).filter P =
      ((arcs G).filter P).filter fun p => paint p = k := by
    ext; simp [palette];tauto
  simp_rw [he]
  exact (card_eq_sum_card_fiberwise (f := paint) (s := (arcs G).filter P)
    (t := univ) (fun _ _ => mem_univ _)).symm

omit [Fintype B] in
theorem lit_total (G : I → I → Prop) (paint : I × I → C) (d : B → Block I)
    (x : Bits I) (a c : B) :
    (∑ k, (lit G (palette G paint k) d a c x).card) = (lit G (arcs G) d a c x).card := by
  simp only [lit,cuts,filter_filter]
  exact painted G paint _

def touches (G : I → I → Prop) (S : Finset I) :=
  (arcs G).filter fun p => p.1 ∈ S ∨ p.2 ∈ S

omit [Fintype B] in
theorem touch_bound (hg : Sparse G k) (S : Finset I) : (touches G S).card ≤ 200 * S.card := by
  have hh : touches G S ⊆ between G S univ ∪ between G univ S := by
    intro p hp
    obtain ⟨hl,hr⟩ := mem_filter.mp hp
    obtain hu := mem_arcs.mp hl
    simp [hu]
    exact hr
  have hv := (card_le_card hh).trans (card_union_le _ _)
  change _ ≤ countTo G S univ + countTo G univ S at hv
  rw [reverse hg.sym univ S] at hv
  have ha := cap hg.degree S univ
  omega

theorem Absent.mask (h : Absent G side (palette G paint) d ℓ x)
    (hx : Pass d x) (hn : a ≠ c) :
    (cuts G (arcs G) d a c x).card ≤ 2 * (lit G (arcs G) d a c x).card +
      (960 * (touches G (twiceIn d x a c)).card + Fintype.card C * ℓ) := by
  have hh (j : C) :
      (cuts G (palette G paint j) d a c x).card ≤
        2 * (lit G (palette G paint j) d a c x).card +
          (960 * (clash (palette G paint j) d a c x).card + ℓ) := by
    by_contra! hu
    exact h (a,c,.inl (j,size (clash (palette G paint j) d a c x))) ⟨hn,hx,rfl,hu.le⟩
  have hu := sum_le_sum (s := univ) (fun j _ => hh j)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,lit_total,
    sum_const,card_univ,smul_eq_mul] at hu
  rw [twiceIn,ite_eq_right hn]
  unfold cuts at hu
  unfold clash at hu
  simp_rw [painted G paint] at hu
  exact hu

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
