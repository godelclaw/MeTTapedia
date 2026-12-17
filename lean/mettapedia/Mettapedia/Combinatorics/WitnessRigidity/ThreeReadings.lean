import Mettapedia.Combinatorics.WitnessRigidity.TwoSites

/-!
# Eliminating the common quadratic part with three linear readings

Reserve the two coordinates of a forbidden-value test. Match the
test and the two mixed slopes on the other coordinates. The two
continuations now differ by a constant. They are both zero at the
same forbidden assignment, so the constant vanishes.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Syndrome

open QuadraticCut

variable {ι : Type*} [DecidableEq ι] {M : Finset (Finset ι)}
  {S Y H X T x y : Finset ι} {i j : ι} {b : F} {d : ι → F} {q f : Finset ι → F}
variable {a : ι → ι → F}

abbrev TripleSpace := F × F × F

def triple (d : ι → F) (a : ι → ι → F) (i j k : ι) : TripleSpace := (d k,a i k,a j k)

omit [DecidableEq ι] in
theorem triple_eq (d : ι → F) (a : ι → ι → F) (i j : ι) (x : Finset ι) :
    total (triple d a i j) x = (total d x,QuadraticCut.read a x i,QuadraticCut.read a x j) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [total,QuadraticCut.read,triple,Prod.fst_sum,Prod.snd_sum]

theorem three (law : Cross X {i,j} q q a)
    (hx : x ⊆ X) (hy : y ⊆ X)
    (eq : total (triple d a i j) x = total (triple d a i j) y)
    (ij : i ≠ j) (di : d i ≠ 0) (dj : d j ≠ 0)
    (kill : ∀ z ⊆ X, ∀ t ⊆ ({i,j} : Finset ι), b + total d z + total d t = 2 →
      q (z ∪ t) = 0) :
    ∀ t ⊆ ({i,j} : Finset ι), q (x ∪ t) = q (y ∪ t) := by
  rw [triple_eq,triple_eq,Prod.mk.injEq,Prod.mk.injEq] at eq
  have g (t) (ht : t ⊆ ({i,j} : Finset ι)) :
      q (x ∪ t) - q (y ∪ t) = q x - q y := by
    rw [law _ hx _ hy _ ht]
    apply add_eq_left.mpr
    apply sum_eq_zero
    intro k hk
    rcases mem_insert.mp (ht hk) with rfl|e
    · exact sub_eq_zero.mpr eq.2.1
    rw [mem_singleton.mp e,eq.2.2,sub_self]
  obtain ⟨w,sub,v⟩ := pair_hits ij di dj (2-(b + total d x))
  have u := g w sub
  rw [kill _ hx _ sub (by rw [v,add_sub_cancel]),
    kill _ hy _ sub (by rw [v,eq.1,add_sub_cancel]),sub_self] at u
  exact fun t ht => sub_eq_zero.mp ((g t ht).trans u.symm)

theorem forced [Fintype ι] (k : DegreeLE q 2) (m : projection M S = accepted q S)
    (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) (di : d i ≠ 0) (dj : d j ≠ 0)
    (nz : ∀ x ∈ projection M S, b + total d x ≠ 2) :
    ∃ c : ι → TripleSpace, Saturated M S (S \ {i,j}) c := by
  let H : Finset ι := {i,j}
  have sub : H ⊆ S := insert_subset hi (singleton_subset_iff.mpr hj)
  obtain ⟨a,law⟩ := separable (show Disjoint (S \ H) H from sdiff_disjoint) k
  let c := triple d a i j
  have kill (z) (hz : z ⊆ S \ H) (t) (ht : t ⊆ H)
      (g : b + total d z + total d t = 2) : q (z ∪ t) = 0 := by
    by_contra v
    apply nz (z ∪ t) (m.symm ▸ (show z ∪ t ∈ accepted q S from
      mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hz.trans sdiff_subset) (ht.trans sub)),v⟩))
    rw [total_union d (sdiff_disjoint.mono hz ht),← add_assoc,g]
  refine ⟨c,?_⟩
  intro x hx y hy same e
  have eq : S \ (S \ H) = H := by ext; simp; grind
  change x ∩ (S \ (S \ H)) = y ∩ (S \ (S \ H)) at same
  rw [eq] at same
  rw [m,accepted,mem_filter,mem_powerset] at hx ⊢
  have tail : total c (x ∩ (S \ H)) = total c (y ∩ (S \ H)) := by
    have r := decompose sub c x
    have v := decompose sub c y
    rw [inter_eq_left.mpr hx.1,same] at r
    rw [inter_eq_left.mpr hy] at v
    exact add_right_cancel (r.symm.trans (e.trans v))
  have g := three law inter_subset_right inter_subset_right tail ij di dj kill
    (y ∩ H) inter_subset_right
  rw [← same,split x sub,inter_eq_left.mpr hx.1,same,split y sub,inter_eq_left.mpr hy] at g
  exact ⟨hy,g ▸ hx.2⟩

theorem three_dim : Module.finrank F TripleSpace = 3 := by
  simp [TripleSpace,Module.finrank_prod]

/-- At most one further freely extendible bit is used to set up
the three readings. The other changes an input outside Y. -/
theorem three_sums [Fintype ι] (k : DegreeLE q 2) (m : projection M S = accepted q S)
    (out : Outputs M S) (bad : ¬ CopyBasis M S) (s : Y ⊆ S) (full : Full M Y) :
    ∃ (T : Finset ι) (c : ι → TripleSpace), T ⊆ Y ∧ Y.card ≤ T.card + 4 ∧ Reduced M S T c := by
  obtain ⟨b,d,i,j,hi,hj,ij,di,dj,nz⟩ := out.pair bad s full
  obtain ⟨c,h⟩ := forced k m (mem_sdiff.mp hi).1 hj ij di dj nz
  have le : Y.erase j ⊆ S \ {i,j} := by
    intro u hu
    obtain ⟨ne,e⟩ := mem_erase.mp hu
    have vi : u ≠ i := fun t => (mem_sdiff.mp hi).2 (t ▸ e)
    exact mem_sdiff.mpr ⟨s e,by simp [vi,ne]⟩
  have r : Y.erase j ⊆ Y := erase_subset _ _
  obtain ⟨T,sub,sz,g⟩ := (h.sub le).reduce (r.trans s) (full.sub r) out
  rw [three_dim] at sz
  have := card_le_card (show Y ⊆ insert j (Y.erase j) by
    intro u hu
    by_cases e : u = j
    · simp [e]
    exact mem_insert_of_mem (mem_erase.mpr ⟨e,hu⟩))
  have := card_insert_le j (Y.erase j)
  exact ⟨T,c,sub.trans r,by omega,g⟩

theorem bounded_branches [Fintype ι] (k : DegreeLE q 2) (m : projection M S = accepted q S)
    (out : Outputs M S) (bad : ¬ CopyBasis M S) (s : Y ⊆ S) (full : Full M Y)
    (bnd : S.card ≤ Y.card + 2) :
    ∃ (T : Finset ι) (c : ι → TripleSpace), Reduced M S T c ∧
      (S \ T).card ≤ 6 ∧ (M.image (key c S T)).card ≤ 1728 := by
  obtain ⟨T,c,_,sz,h⟩ := three_sums k m out bad s full
  have le : (S \ T).card ≤ 6 := by rw [card_sdiff_of_subset h.free]; omega
  refine ⟨T,c,h,le,(key_count ..).trans ?_⟩
  rw [cardinality TripleSpace,three_dim]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) le)

end Syndrome

end Mettapedia.Combinatorics.WitnessRigidity
