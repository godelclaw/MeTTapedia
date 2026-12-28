import Mettapedia.Combinatorics.WitnessRigidity.PrivateMarginal

/-!
# One coordinate for each observable pattern
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap
open scoped Classical

noncomputable section

variable {A L X R : Type*} [Fintype X] [AddCommGroup R]
variable {J S : Finset A} {d b y z : A → L} {i : A}
variable {f : X → A → L} {u v : X → R}
variable [Fintype L] [Fintype A] {H : Finset (Finset A)}

/-- H lists the sets of coordinates left free. A marginal may be taken on
any set disjoint from one of them. -/
def Allowed (H : Finset (Finset A)) (J : Finset A) := ∃ S ∈ H, Disjoint S J

omit [Fintype A] in
theorem Allowed.mono (h : Allowed H J) (hs : S ⊆ J) : Allowed H S := by
  obtain ⟨T,ht,hd⟩ := h
  exact ⟨T,ht,hd.mono_right hs⟩

def support (b y : A → L) := univ.filter (fun i => y i ≠ b i)

omit [Fintype L] in
@[simp] theorem mem_support : i ∈ support b y ↔ y i ≠ b i := by simp [support]

def basis (H : Finset (Finset A)) (b : A → L) :=
  univ.filter (fun y => Allowed H (support b y))

@[simp] theorem mem_basis : y ∈ basis H b ↔ Allowed H (support b y) := by simp [basis]

theorem basis_iff : y ∈ basis H b ↔ ∃ S ∈ H, agrees S b y := by
  simp [Allowed,disjoint_left,agrees]

def summary (H : Finset (Finset A)) (b : A → L) (f : X → A → L) (u : X → R)
    (w : basis H b) := marginal f u (support b w.val) w.val

theorem anchored (he : summary H b f u = summary H b f v)
    (hj : Allowed H J) (hy : ∀ i ∈ J, y i ≠ b i) :
    marginal f u J y = marginal f v J y := by
  let z := fun i => if i ∈ J then y i else b i
  have hz : agrees J y z := fun i hi => ite_eq_left hi
  have hs : support b z = J := by
    ext i
    by_cases h : i ∈ J
    · simp [z,h,hy i h]
    · simp [z,h]
  have hw : z ∈ basis H b := mem_basis.mpr (hs.symm ▸ hj)
  rw [marginal_eq _ _ hz,marginal_eq _ v hz]
  simpa only [summary,hs] using congrFun he ⟨z,hw⟩

theorem restore_bound (he : summary H b f u = summary H b f v) (n : ℕ)
    (hj : Allowed H J) (hy : (J.filter fun i => y i = b i).card ≤ n) :
    marginal f u J y = marginal f v J y := by
  induction n generalizing J y with
  | zero =>
    apply anchored he hj
    intro i hi h
    have := card_pos.mpr (show (J.filter fun j => y j = b j).Nonempty from
      ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)
    omega
  | succ n ih =>
    by_cases ha : ∀ i ∈ J, y i ≠ b i
    · exact anchored he hj ha
    push Not at ha
    obtain ⟨i,hi,hi'⟩ := ha
    have hh := card_erase_lt_of_mem (mem_filter.mpr ⟨hi,hi'⟩ :
      i ∈ J.filter fun j => y j = b j)
    apply recover hi
    · apply ih (hj.mono (erase_subset _ _))
      have he' : ((J.erase i).filter fun j => y j = b j) =
          (J.filter fun j => y j = b j).erase i := by
        ext
        simp [and_assoc]
      rw [he']
      omega
    · intro a ha'
      apply ih hj
      have he' : (J.filter fun j => Function.update y i a j = b j) =
          (J.filter fun j => y j = b j).erase i := by
        ext j
        by_cases hji : j = i
        · subst j
          simp [← hi', ha']
        · simp [hji]
      rw [he']
      omega

theorem summary_iff :
    summary H b f u = summary H b f v ↔
      ∀ J, Allowed H J → ∀ y, marginal f u J y = marginal f v J y := by
  constructor
  · exact fun he _ hj _ => restore_bound he _ hj le_rfl
  · intro h
    funext w
    exact h _ (mem_basis.mp w.property) _

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
