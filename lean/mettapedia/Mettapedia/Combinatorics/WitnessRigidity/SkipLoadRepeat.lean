import Mettapedia.Combinatorics.WitnessRigidity.SkipSparseWitness

/-!
# Summing the overlap charge over every ordered pair of blocks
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

def repeated (d : B → Block I) (x : Bits I) :=
  univ.filter fun i => ∃ a c, a ≠ c ∧ i ∈ (d a).reads x ∧ i ∈ (d c).reads x

def twiceIn (d : B → Block I) (x : Bits I) (a c : B) :=
  if a = c then ∅ else shared d a c x

theorem repeated_iff : i ∈ repeated d x ↔
    ∃ a c, a ≠ c ∧ i ∈ (d a).reads x ∧ i ∈ (d c).reads x := by simp [repeated]

omit [Fintype I] [Fintype B] in
theorem private_iff (d : B → Block I) (a : B) (x : Bits I) (i : I) :
    Private d a x i ↔ i ∈ (d a).reads x ∧ ∀ c, i ∈ (d c).reads x → c = a := Iff.rfl

theorem exclusive (h : i ∉ repeated d x) (hi : i ∈ (d a).reads x) :
    Private d a x i :=
  ⟨hi,fun c hc => Classical.byContradiction fun he => h (repeated_iff.mpr ⟨c,a,he,hc,hi⟩)⟩

omit [Fintype I] in
theorem twice_iff : i ∈ twiceIn d x a c ↔
    a ≠ c ∧ i ∈ (d a).reads x ∧ i ∈ (d c).reads x ∧ i ∉ outside d a c x := by
  by_cases hn : a = c <;> simp only [twiceIn,hn,ne_eq,not_true_eq_false,ite_true,ite_false,
    shared,mem_sdiff,mem_inter,notMem_empty,and_assoc,false_and,not_false_eq_true,true_and]

theorem twice_sub (d : B → Block I) (x : Bits I) (a c : B) :
    twiceIn d x a c ⊆ repeated d x := by
  intro i hi
  obtain ⟨hn,ha,hc,_⟩ := twice_iff.mp hi
  exact repeated_iff.mpr ⟨a,c,hn,ha,hc⟩

omit [Fintype I] in
theorem two_only (d : B → Block I) (x : Bits I) (i : I) :
    (univ.filter fun p : B × B => i ∈ twiceIn d x p.1 p.2).card ≤ 2 := by
  let S := univ.filter fun p : B × B => i ∈ twiceIn d x p.1 p.2
  rcases S.eq_empty_or_nonempty with he|⟨⟨a,c⟩,hp⟩
  · rw [show (univ.filter fun p : B × B => i ∈ twiceIn d x p.1 p.2) = ∅ from he];simp
  obtain ⟨_,_,_,ho⟩ := twice_iff.mp (mem_filter.mp hp).2
  have hh (b : B) (hb : i ∈ (d b).reads x) : b = a ∨ b = c := by
    by_contra! h
    exact ho (mem_out hb h.1 h.2)
  have hs : S ⊆ {(a,c),(c,a)} := by
    rintro ⟨u,v⟩ huv
    obtain ⟨hn,hu,hv,_⟩ := twice_iff.mp (mem_filter.mp huv).2
    change u ≠ v at hn
    rcases hh u hu with rfl|rfl <;> rcases hh v hv with rfl|rfl <;> simp_all
  exact (card_le_card hs).trans ((card_insert_le _ _).trans_eq (by simp))

theorem all_shared (d : B → Block I) (x : Bits I) :
    (∑ a, ∑ c, (twiceIn d x a c).card) ≤ 2 * (repeated d x).card := by
  let f (p : B × B) := twiceIn d x p.1 p.2
  have hh := double_count f (repeated d x) (fun _ => twice_sub _ _ _ _)
  rw [Fintype.sum_prod_type] at hh
  exact hh.trans_le ((sum_le_sum (s := repeated d x) (fun i _ => two_only d x i)).trans_eq
    (by simp [mul_comm]))

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
