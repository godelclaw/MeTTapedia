import Mettapedia.Combinatorics.WitnessRigidity.ThinError
import Mettapedia.Combinatorics.WitnessRigidity.TwoFaces
import Mettapedia.Combinatorics.WitnessRigidity.ExchangeScale

/-!
# A discrepancy invisible on every proper face

If each observation except the all-ones word has just one extension, the
empty-word query can only reveal the discrepancy when every bit is free.
Two faces suffice to realize this geometry.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ExtensionCount

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → F}
  {Y S y x B D : Finset ι} {i : ι} {m : ℕ}

open LocalMoments

def emptyQuery (x : Finset ι) : ℕ := if x = ∅ then 1 else 0

def SingleBelow (f : Finset ι → F) (Y : Finset ι) :=
  ∀ y ⊆ Y, y ≠ Y → counts f Y y = 1

theorem SingleBelow.pivot (one : SingleBelow f Y) (ne : Y.Nonempty)
    (ord : Vanishes f Y.card) : Pivot f Y := by
  refine ⟨ord,?_⟩
  obtain ⟨x,e⟩ := card_eq_one.mp (one ∅ (empty_subset _) ne.ne_empty.symm)
  have z : x ∈ cell f Y ∅ := by simp [e]
  rw [face_eq_sum,e,sum_singleton]
  exact (mem_cell.mp z).1

theorem SingleBelow.full (one : SingleBelow f Y) (ne : Y.Nonempty) :
    error ∅ Y emptyQuery (counts f Y) = (2:ℤ)^Y.card - weight f := by
  have t : total ∅ Y (counts f Y) = weight f := by
    simp [total,counts,← Nat.cast_sum,sum_cell_card]
  have z := one ∅ (empty_subset _) ne.ne_empty.symm
  have m : total ∅ Y emptyQuery = 1 := by simp [total,emptyQuery]
  have h : total ∅ Y (emptyQuery * counts f Y) = 1 := by
    simp [total,emptyQuery,ite_mul,z]
  rw [error,t,m,h,mul_one,one_mul]

theorem SingleBelow.proper (one : SingleBelow f Y) (sub : B ∪ D ⊆ Y)
    (lt : D.card < Y.card) : error B D emptyQuery (counts f Y) = 0 := by
  apply zero
  rintro ⟨i,hi,x,y,a,b⟩
  by_cases e : B = ∅
  · subst B
    rw [empty_union] at sub
    have eq (z) (s : z ⊆ D) : counts f Y z = 1 :=
      one z (s.trans sub) (by intro h; exact lt.not_ge (h ▸ card_le_card s))
    apply b.2.2
    rw [empty_union,empty_union,eq y b.1,eq _ (insert_subset_iff.mpr ⟨hi,b.1⟩)]
  exact a.2.2 (by simp [emptyQuery,e])

def GlobalOnly (f : Finset ι → F) (Y : Finset ι) :=
  Pivot f Y ∧ error ∅ Y emptyQuery (counts f Y) ≠ 0 ∧
    ∀ B D, B ∪ D ⊆ Y → D.card < Y.card → error B D emptyQuery (counts f Y) = 0

theorem SingleBelow.globalOnly (one : SingleBelow f Y) (ne : Y.Nonempty)
    (ord : Vanishes f Y.card) (ex : 2^Y.card < weight f) : GlobalOnly f Y := by
  refine ⟨one.pivot ne ord,?_,fun _ _ => one.proper⟩
  rw [one.full ne,sub_ne_zero]
  exact_mod_cast ex.ne

theorem selector_single (hi : i ∉ Y) :
    SingleBelow (twist (selector i Y (insert i Y)ᶜ)) Y := by
  intro y sub ne
  let T := (insert i Y)ᶜ
  apply card_eq_one.mpr
  refine ⟨T ∪ y,?_⟩
  ext x
  rw [mem_cell,twist,mul_ne_zero_iff,and_iff_right (show (-1:F)^x.card ≠ 0 by simp),
    selector_value,mem_singleton]
  have cov (j) : j ∈ T ↔ j ≠ i ∧ j ∉ Y := by simp [T]
  constructor
  · rintro ⟨a,b⟩
    have n : ¬Y ⊆ x := fun s => ne (b ▸ inter_eq_right.mpr s)
    by_cases v : i ∈ x
    · simp [v,monomial,n] at a
    have u : T ⊆ x := by simpa [v,monomial,T] using a
    subst y
    ext j
    simp only [mem_union,mem_inter]
    grind
  rintro rfl
  have h : i ∉ T ∪ y := by simp [T,notMem_mono sub hi]
  rw [ite_eq_right h]
  refine ⟨by rw [monomial,ite_eq_left (show T ⊆ T ∪ y from subset_union_left)]; decide,?_⟩
  ext j
  simp only [mem_union,mem_inter]
  grind


/-- For every positive visible dimension, at exactly twice the minimum
the only fair face displaying the bias can be the whole cube. -/
theorem twice_global (size : Fintype.card ι = 2*m+1) (pos : 0 < m) :
    ∃ (g : Finset ι → F) (Y : Finset ι), Y.card = m ∧ Indicator g ∧ DegreeLE g (m+1) ∧
      ¬DegreeLE g m ∧ weight g = 2*2^m ∧ GlobalOnly (twist g) Y := by
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < (univ : Finset ι).card by rw [card_univ,size]; omega)
  have size' := card_erase_of_mem (mem_univ i)
  rw [card_univ,size] at size'
  have nz : 0 < (powersetCard m (univ.erase i)).card := by
    rw [card_powersetCard]
    exact Nat.choose_pos (by omega)
  obtain ⟨Y,hy⟩ := card_pos.mp nz
  obtain ⟨sub,sy⟩ := mem_powersetCard.mp hy
  have a : i ∉ Y := notMem_mono sub (notMem_erase i _)
  let T := (insert i Y)ᶜ
  have b : i ∉ T := by simp [T]
  have z : T.card = m := by unfold T; rw [card_compl,card_insert_of_notMem a]; omega
  have d : DegreeLE (selector i Y T) (m+1) := by
    exact ((((monomial_cost F (insert i Y)).mono (by rw [card_insert_of_notMem a,sy])).add
      ((monomial_cost F T).mono (by omega))).sub
      ((monomial_cost F (insert i T)).mono (by rw [card_insert_of_notMem b,z]))).degree
  have e : weight (selector i Y T) = 2*2^m := by
    have w := selector_weight a b
    rw [show Yᶜ.card = m+1 by rw [card_compl,size,sy]; omega,
      show Tᶜ.card = m+1 by rw [card_compl,size,z]; omega,pow_succ] at w
    omega
  have g : GlobalOnly (twist (selector i Y T)) Y := by
    apply (selector_single a).globalOnly (card_pos.mp (sy.symm ▸ pos : 0 < Y.card))
    · have h := degree_iff.mp d
      rwa [size,show 2*m+1-(m+1) = Y.card by omega] at h
    rw [weight_twist,e,sy]
    have := Nat.one_le_pow m 2 (by decide)
    omega
  refine ⟨_,Y,sy,?_,d,?_,e,g⟩
  · intro x
    rw [selector_value]
    simp only [monomial]
    split_ifs <;> simp
  intro low
  have := g.1.le (degree_iff.mp low)
  omega

theorem swap_single (Y : Finset ι) : SingleBelow (twist (swapped Yᶜ Y)) Y := by
  intro y sub ne
  apply card_eq_one.mpr
  refine ⟨Yᶜ ∪ y,?_⟩
  ext x
  rw [mem_cell,twist,mul_ne_zero_iff,and_iff_right (show (-1:F)^x.card ≠ 0 by simp),
    mem_singleton]
  constructor
  · rintro ⟨a,b⟩
    have n : ¬Y ⊆ x := fun s => ne (b ▸ inter_eq_right.mpr s)
    have u : Yᶜ ⊆ x := by simpa [swapped,monomial,n] using a
    subst y
    ext j
    have hj : j ∉ Y → j ∈ x := fun v => u (mem_compl.mpr v)
    simp only [mem_union,mem_inter,mem_compl]
    grind
  rintro rfl
  have e : (Yᶜ ∪ y) ∩ Y = y := by
    ext j
    simp only [mem_union,mem_inter,mem_compl]
    grind
  have n : ¬Y ⊆ Yᶜ ∪ y := fun s => ne (e ▸ inter_eq_right.mpr s)
  exact ⟨by simp [swapped,monomial,n,subset_union_left],e⟩

/-- For signed tables, the necessary number of free bits already grows
linearly in the affine excess at the sharp steps just below twice minimum. -/
theorem swap_global (size : Fintype.card ι = 2*Y.card) (pos : 2 ≤ Y.card) :
    DegreeLE (swapped Yᶜ Y) Y.card ∧ weight (swapped Yᶜ Y) + 2 = 2 * 2^Y.card ∧
    GlobalOnly (twist (swapped Yᶜ Y)) Y := by
  have g : Y ∈ grid Yᶜ Y.card Y.card := by
    rw [grid_mem]
    have a : Yᶜ \ Y = Yᶜ := by ext; simp
    have b : Y \ Yᶜ = Y := by ext; simp
    rw [a,b,card_compl,size]
    omega
  obtain ⟨deg,_,p⟩ := exchange_lead g (by omega)
  rw [card_compl,size,show 2*Y.card-Y.card = Y.card by omega] at deg
  rw [compl_compl] at p
  have w := swap_weight g
  have e : (Yᶜ ∪ Y)ᶜ = ∅ := by ext; simp
  rw [e,card_empty,pow_zero,one_mul,mul_one] at w
  refine ⟨deg,by omega,(swap_single Y).globalOnly (card_pos.mp (by omega)) p.lower ?_⟩
  rw [weight_twist]
  have := Nat.pow_le_pow_right (by decide : 0 < 2) pos
  omega

end ExtensionCount

end Mettapedia.Combinatorics.WitnessRigidity
