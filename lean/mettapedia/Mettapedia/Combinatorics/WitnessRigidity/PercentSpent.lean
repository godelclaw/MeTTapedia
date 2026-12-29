import Mettapedia.Combinatorics.WitnessRigidity.PercentSolo

/-!
# A separate charge for occupied edges at shared endpoints
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B] {G : I → I → Prop} {k : ℕ}
variable {A K T S : Finset I} {D : B → Finset I} {i j : I} {p : I × I}
variable {d : B → Block I} {x : Bits I} {side : I → Bool} {a c : B} {t : Bool}

theorem spent_bound (hg : Sparse G k) (hl : ∀ i, ¬ G i i) (d : B → Block I)
    (x : Bits I) (a c : B) :
    (spent G (arcs G) d a c x).card ≤
      200 * (activeGroup x (shared d a c x)).card + 2 * (solo G x (shared d a c x)).card := by
  let S := shared d a c x
  let W := points G x S
  let U := touches G (activeGroup x S)
  have he : spent G (arcs G) d a c x ⊆ U ∪ (W ∪ W.image Prod.swap) := by
    rintro ⟨i,j⟩ hp
    obtain ⟨hc,ht⟩ := mem_inter.mp hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hc
    obtain ⟨hu,hv⟩ := occupied_iff.mp ht
    have hh := (mem_filter.mp hu).2.2.2
    have hij : G i j := mem_arcs.mp ha
    rcases hb with hi|hj <;> rcases hv with hi'|hj'
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,Or.inl (mem_filter.mpr ⟨hi,hi'⟩)⟩)
    · exact mem_union_right _ (mem_union_left _
        (solo_of_clean hl hh hi hij hj' (Or.inl rfl)))
    · have hq : (j,i) ∈ W := solo_of_clean hl hh hj (hg.sym i j hij) hi' (Or.inr rfl)
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,hq,rfl⟩))
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,Or.inr (mem_filter.mpr ⟨hj,hj'⟩)⟩)
  apply (card_le_card he).trans
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (touch_bound hg _)
    ((card_union_le _ _).trans (Nat.add_le_add (points_le _ _ _)
      (card_image_le.trans (points_le _ _ _)))))

variable {C : Type*} [Fintype C] {paint : I × I → C}

omit [Fintype B] in
theorem onArc_bound (hg : Sparse G k) (S : Finset I) (paint : I × I → C) :
    (∑ j, onArc (palette G paint j) S) ≤ 200 * S.card := by
  simp only [onArc,sum_add_distrib,painted]
  have hl : (arcs G).filter (fun p => p.1 ∈ S) = between G S univ := by ext; simp
  have hr : (arcs G).filter (fun p => p.2 ∈ S) = between G univ S := by ext; simp
  rw [hl,hr]
  change countTo G S univ + countTo G univ S ≤ _
  rw [SkipSparse.reverse hg.sym univ]
  have hh := cap hg.degree S univ
  omega

theorem spent_total (G : I → I → Prop) (paint : I × I → C)
    (d : B → Block I) (x : Bits I) (a c : B) :
    (∑ j, (spent G (palette G paint j) d a c x).card) =
      (spent G (arcs G) d a c x).card := by
  let P (p : I × I) := p ∈ spent G (arcs G) d a c x
  have he (j : C) : spent G (palette G paint j) d a c x = (palette G paint j).filter P := by
    ext p
    simp [P,spent,clash,occupied,released,palette]
    tauto
  simp_rw [he]
  rw [painted]
  apply congrArg Finset.card
  ext p
  simp only [mem_filter,P,and_iff_right_iff_imp]
  exact fun hp => (mem_filter.mp (mem_inter.mp hp).1).1

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
