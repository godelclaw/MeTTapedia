import Mettapedia.Combinatorics.WitnessRigidity.ProbeProjectionCertificate
import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutCompose
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingScore
import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleColumns

/-!
# The exact cost on the blank input is partial vertex cover
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArcSample
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation ProbeProjection WitnessCut SkipSparse SkipLoad SkipTrace
open scoped Classical

noncomputable section

variable {I K : Type*} [Fintype I] {G : I → I → Prop} {x y : Bits I}
variable {F : K → Finset (Bits I)} {m n : ℕ}


variable {J : Type*} {p : Wiring I J} {R : Bits J → Bits I → Prop}
variable {U : Finset I} {s : ℕ} {side : I → Bool}


def rest (U : Finset I) : Bits I := fun i => decide (i ∉ U)

def Covers (G : I → I → Prop) (U : Finset I) :=
  Allowed G (rest U)

theorem certifies (h : ∀ x y, R (p.bit x) y ↔ solution G x y) :
    p.Certifies (fun z => Success (R z) (columns G F)) blank U ↔ Covers G U := by
  have he (x j) : Success (R (p.bit x)) (columns G F) j ↔
      Success (solution G x) (columns G F) j := success_congr fun y _ => h x y
  constructor
  · rintro ⟨j,hj⟩
    have hh := (he blank j).mp (hj blank (fun _ _ => rfl))
    have hj' := (separation G F _ _ hh).1 (blank_legal _)
    subst j
    apply (positive (F := F)).mp
    exact (he _ _).mp (hj (rest U) (by intro i hi;simp [rest,blank,hi]))
  · intro hc
    refine ⟨none,?_⟩
    intro x hx
    apply (he _ _).mpr
    apply positive.mpr
    refine (Nat.mul_le_mul_left 4 (card_le_card (conflicts_sub G ?_))).trans hc
    intro i hi
    simp only [rest,decide_eq_true_eq]
    exact fun hu => Bool.false_ne_true ((hx i hu).trans hi)

theorem cover_iff [Fintype J] [DecidableEq J]
    (h : ∀ x y, R (p.bit x) y ↔ solution G x y)
    (hv : Valid R (columns G F)) :
    (∃ (d : ℕ) (t : QueryTree J Bool (Index G K) d),
      (∀ y, Success (R (p.bit y)) (columns G F) (t.run (p.bit y))) ∧
        (t.trace (p.bit blank)).card ≤ n) ↔
      ∃ U : Finset I, U.card ≤ n ∧ Covers G U := by
  have he (x) := hv (p.bit x) ⟨blank,(h x _).mpr (satisfies G x)⟩
  rw [Wiring.certificate_iff (R := fun z => Success (R z) (columns G F)) he]
  exact exists_congr fun U => and_congr_right (fun _ => certifies h)

theorem residual (hg : Sparse G s) (U : Finset I) :
    (arcs G).card ≤ (conflicts G (rest U)).card + 200*U.card := by
  have hh : arcs G ⊆ conflicts G (rest U) ∪ touches G U := by
    rintro ⟨i,j⟩ h
    by_cases hn : i ∈ U ∨ j ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨h,hn⟩)
    have := mem_arcs.mp h
    exact mem_union_left _ (conflict.mpr ⟨this,by simp [rest,(not_or.mp hn).1],
      by simp [rest,(not_or.mp hn).2]⟩)
  exact (card_le_card hh).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (touch_bound hg U) _))

theorem Covers.lower (h : Covers G U) (hg : Sparse G s) :
    4*(arcs G).card ≤ 3*Fintype.card I + 800*U.card := by
  unfold Covers Allowed at h
  have := residual hg U
  omega

theorem upper (hg : Sparse G s) (ha : Across G side)
    (hb : 2*(right side).card = Fintype.card I) :
    ∃ U : Finset I, Covers G U ∧ U.card = Fintype.card I/2 - 3*Fintype.card I/800 := by
  obtain ⟨V,hv,he⟩ := exists_subset_card_eq
    (show 3*Fintype.card I/800 ≤ (right side).card by omega)
  let U := right side \ V
  have hh : conflicts G (rest U) ⊆ touches G V := by
    rintro ⟨i,j⟩ h
    obtain ⟨h,hi,hj⟩ := conflict.mp h
    have ht (i) (hi : rest U i = true) (hs : side i = false) : i ∈ V := by
      by_contra hn
      exact (of_decide_eq_true hi) (mem_sdiff.mpr ⟨mem_right.mpr hs,hn⟩)
    refine mem_filter.mpr ⟨mem_arcs.mpr h,?_⟩
    have hs := ha i j h
    cases he : side i
    · exact Or.inl (ht i hi he)
    · exact Or.inr (ht j hj (Bool.eq_false_iff.mpr (fun hj => hs (he.trans hj.symm))))
  have hl := (card_le_card hh).trans (touch_bound hg V)
  refine ⟨U,?_,?_⟩
  · unfold Covers Allowed
    omega
  · rw [show U = right side \ V by rfl,card_sdiff_of_subset hv]
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArcSample
