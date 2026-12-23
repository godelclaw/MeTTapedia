import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawQuota

/-!
# Dichotomizing arbitrary readings around one joint label
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable [Fintype I]

/-- Record exactly the positions that differ from a fixed transcript. -/
def mask (z : ∀ i, A i) (v : ∀ i, A i) := univ.filter fun i => v i ≠ z i

omit [Fintype X] [Fintype Y] in
theorem mask_nil (z v : ∀ i, A i) : mask z v = ∅ ↔ v = z := by
  simp [mask,filter_eq_empty_iff,funext_iff]

omit [Fintype X] [Fintype Y] in
theorem mask_erase {i : I} {v w : ∀ i, A i} (z : ∀ i, A i) (h : omitAt i v = omitAt i w) :
    (mask z v).erase i = (mask z w).erase i := by
  ext j
  by_cases hj : j = i
  · simp [hj]
  have he : v j = w j := congrFun h ⟨j,hj⟩
  simp [mask,he]

theorem erased_equal (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (z : ∀ i, A i) (i : I) :
    Equal p q (fun x => (mask z (f x)).erase i) (fun y => (mask z (g y)).erase i) := by
  obtain ⟨π,hπ,ha⟩ := (equal_iff hp.nn hq.nn).mp (h i)
  exact agree_equal hπ fun x y hxy => mask_erase z (ha x y hxy)

omit [Fintype I] in
theorem split_mass (p : X → ℝ) (v : X → Finset I) {i : I} {s : Finset I} (hi : i ∉ s) :
    mass p (fun x => (v x).erase i) s = mass p v s + mass p v (insert i s) := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : i ∈ v x
  · have hn : v x ≠ s := fun he => hi (he ▸ hx)
    have he : (v x).erase i = s ↔ v x = insert i s := by
      exact ⟨fun h => by rw [← h,insert_erase hx],
        fun h => by rw [h,erase_insert hi]⟩
    simp [he,hn]
  have hn : v x ≠ insert i s := fun he => hx (he.symm ▸ mem_insert_self _ _)
  simp [erase_eq_of_notMem hx,hn]

def imbalance (p : X → ℝ) (q : Y → ℝ) (f : X → ∀ i, A i) (g : Y → ∀ i, A i)
    (z : ∀ i, A i) (s : Finset I) :=
  mass p (mask z ∘ f) s - mass q (mask z ∘ g) s

theorem flip (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (z : ∀ i, A i) {s : Finset I} {i : I} (hi : i ∉ s) :
    imbalance p q f g z (insert i s) = -imbalance p q f g z s := by
  have he := erased_equal hp hq h z i s
  have hs := (split_mass p (mask z ∘ f) hi).symm.trans
    (he.trans (split_mass q (mask z ∘ g) hi))
  unfold imbalance
  linarith only [hs]

theorem alternating (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (z : ∀ i, A i) (s : Finset I) :
    imbalance p q f g z s = (-1 : ℝ)^s.card * (mass p f z - mass q g z) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [imbalance,mass,mask_nil]
    congr 1
    · exact sum_congr rfl fun x _ => by by_cases hx : f x = z <;> simp [hx]
    · exact sum_congr rfl fun y _ => by by_cases hy : g y = z <;> simp [hy]
  | @insert i s hi ih =>
    rw [flip hp hq h z hi,ih,card_insert_of_notMem hi,pow_succ]
    ring

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
