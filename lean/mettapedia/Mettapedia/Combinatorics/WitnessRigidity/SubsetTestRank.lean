import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestCanonical

/-!
# A binomial rank bound for alternating pairings with arbitrary fixed columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V] {t d : ℕ}
open Sum
variable (e : Frame V t d)

variable {X Y : Type*} [Fintype X] [Fintype Y]
  (B : Matrix V V K) (G : Y → Fin t → V → K) (D : Fin d → V → K)

/-- Each row consists of determinants against all choices of the second block. -/
def values (F : Fin t → V → K) (y : Y) := (stack e F (G y) D).det

noncomputable def standard (I : Slice (Pair t) t) :=
  values e G D (takeCols B fun i => e (inl (pick I i)))

omit [Fintype Y] in
theorem reduces (fixed : ∀ i x, B x (e (inr i)) = D i x) (v : Fin t → V) :
    values e G D (takeCols B v) ∈ Submodule.span K (Set.range (standard e B G D)) := by
  by_cases h : ∀ y, (stack e (takeCols B v) (G y) D).det = 0
  · have eq : values e G D (takeCols B v) = 0 := funext h
    rw [eq]
    exact Submodule.zero_mem _
  obtain ⟨y,nz⟩ := not_forall.mp h
  obtain ⟨I,p,eq⟩ := active e B (G y) D v fixed nz
  have move : values e G D (takeCols B v) = signValue K (shuffle e p) • standard e B G D I := by
    funext j
    rw [eq]
    exact reorder e p (takeCols B fun i => e (inl (pick I i))) (G j) D
  rw [move]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I,rfl⟩)

omit [Fintype Y] in
theorem spans (fixed : ∀ i x, B x (e (inr i)) = D i x) (unit : B.det ≠ 0)
    (F : Fin t → V → K) :
    values e G D F ∈ Submodule.span K (Set.range (standard e B G D)) := by
  obtain ⟨a,ha⟩ := coordinates F B unit
  have eq : values e G D F = ∑ v : Fin t → V, (∏ i, a i (v i)) • values e G D (takeCols B v) := by
    funext j
    simp only [values,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact expand e F (G j) D B a ha
  rw [eq]
  exact Submodule.sum_mem _ (fun v _ => Submodule.smul_mem _ _ (reduces e B G D fixed v))

def pairing (F : X → Fin t → V → K) : Matrix X Y K := of (fun x => values e G D (F x))

theorem rank_pairing (F : X → Fin t → V → K) :
    (pairing e G D F).rank ≤ (2*t).choose t := by
  by_cases h : ∀ x y, (stack e (F x) (G y) D).det = 0
  · have eq : pairing e G D F = 0 := by ext x y; exact h x y
    simp [eq]
  obtain ⟨x,hx⟩ := not_forall.mp h
  obtain ⟨y,nz⟩ := not_forall.mp hx
  let C := stack e (F x) (G y) D
  have inc : Submodule.span K (Set.range (pairing e G D F).row) ≤
      Submodule.span K (Set.range (standard e C G D)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact spans e C G D (last e _ _ _) nz (F i)
  rw [rank_eq_finrank_span_row]
  refine (Submodule.finrank_mono inc).trans ((finrank_range_le_card (R := K)
    (standard e C G D)).trans_eq ?_)
  rw [size,Fintype.card_sum,Fintype.card_fin,two_mul]

end Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
