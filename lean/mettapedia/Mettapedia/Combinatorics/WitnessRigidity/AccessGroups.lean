import Mettapedia.Combinatorics.WitnessRigidity.AccessIndex
import Mettapedia.Combinatorics.WitnessRigidity.AccessPolynomial

/-!
# Sharp response cost at every polynomial degree over the ternary field

Each advice monomial T has two disjoint groups of d − |T| public
cells. Each cell is itself a conjunction of e raw bits. The coefficient
counts how many of the two groups are incomplete. It vanishes exactly
when both are complete. All of these tests are packed into one scalar
polynomial response.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

open Observation
namespace Groups

variable {H : Type*} [Fintype H] [DecidableEq H] {d e : ℕ}

abbrev Cell (H : Type*) (d : ℕ) := Σ T : Finset H, Bool × Fin (d-#T)
abbrev Raw (H : Type*) (d e : ℕ) := Cell H d × Fin e

omit [Fintype H] [DecidableEq H] in
def group (d : ℕ) (T : Finset H) (b : Bool) : Finset (Cell H d) :=
  (univ : Finset (Fin (d-#T))).map
    ⟨fun i => ⟨T,b,i⟩,by intro i j h; simpa using h⟩

omit [Fintype H] [DecidableEq H] in
theorem size (d : ℕ) (T : Finset H) (b : Bool) : #(group d T b) = d-#T := by
  simp [group]

theorem raw_size (H : Type*) [Fintype H] [DecidableEq H] (d e : ℕ) :
    Fintype.card (Raw H d e) = charge H d * (e+e) := by
  simp only [Raw,Cell,Fintype.card_prod,Fintype.card_sigma,Fintype.card_bool,
    Fintype.card_fin,charge,← mul_sum]
  ring

def value (d : ℕ) (T : Finset H) (z : Finset (Cell H d)) :=
  (2:F) - monomial F (group d T true) z - monomial F (group d T false) z

omit [Fintype H] in
theorem value_zero (d : ℕ) (T : Finset H) (z : Finset (Cell H d)) :
    value d T z = 0 ↔ ∀ b, group d T b ⊆ z := by
  unfold value monomial
  rw [Bool.forall_bool]
  by_cases a : group d T false ⊆ z <;> by_cases b : group d T true ⊆ z <;>
    simp [a,b] <;> decide

def decoder (d : ℕ) (a : Finset (Cell H d ⊕ H)) :=
  ∑ T, value d T a.toLeft * monomial F T a.toRight

theorem decoder_degree (d : ℕ) : DegreeLE (decoder (H := H) d) d := by
  apply power_id.mp
  refine Observation.sum univ (fun T (a : Finset (Cell H d ⊕ H)) =>
    value d T a.toLeft * monomial F T a.toRight) ?_
  intro T _
  by_cases h : #T ≤ d
  · have m (b : Bool) :
        (fun a : Finset (Cell H d ⊕ H) => monomial F (group d T b) a.toLeft) ∈
          power (bits F id) (d-#T) := by
      have u := read_monomial F (id : Finset (Cell H d ⊕ H) → _)
        ((group d T b).disjSum ∅)
      simpa [monomial,-disjSum_empty,-empty_disjSum,disjSum_subset,size] using u
    have r : (fun a : Finset (Cell H d ⊕ H) => monomial F T a.toRight) ∈
        power (bits F id) (#T) := by
      have u := read_monomial F (id : Finset (Cell H d ⊕ H) → _)
        ((∅ : Finset (Cell H d)).disjSum T)
      simpa [monomial,-disjSum_empty,-empty_disjSum,disjSum_subset] using u
    exact power_mono (Nat.sub_add_cancel h).le
      (multiply (Submodule.sub_mem _ (Submodule.sub_mem _ (constant 2) (m true)) (m false)) r)
  have z (x : Finset (Cell H d)) : value d T x = 0 := by
    refine (value_zero ..).mpr (fun b => ?_)
    rw [card_eq_zero.mp ((size d T b).trans (Nat.sub_eq_zero_of_le (le_of_not_ge h)))]
    exact empty_subset _
  simp only [z,zero_mul]
  exact constant 0

theorem all_zero {z : Finset (Cell H d)} (h : ∀ a, decoder d (z.disjSum a) = 0) : z = univ := by
  have v (T : Finset H) : value d T z = 0 := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      have u := h T
      simp only [decoder,toLeft_disjSum,toRight_disjSum] at u
      rw [sum_eq_single_of_mem T (mem_univ _)] at u
      · simpa [monomial] using u
      intro A _ ne
      by_cases sub : A ⊆ T
      · rw [ih A (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩),zero_mul]
      simp [monomial,sub]
  apply eq_univ_of_forall
  rintro ⟨T,b,i⟩
  exact (value_zero d T z).mp (v T) b (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

def portion (e : ℕ) (j : Cell H d) : Finset (Raw H d e) :=
  (univ : Finset (Fin e)).map ⟨fun i => (j,i),fun _ _ h => (Prod.mk.inj h).2⟩

def writer (x : Finset (Raw H d e)) : Finset (Cell H d) :=
  univ.filter (fun j => portion e j ⊆ x)

theorem cheap (H : Type*) [Fintype H] [DecidableEq H] (d e : ℕ) :
    EncodesAt (bits F id) (writer (H := H) (d := d) (e := e)) e := by
  intro j
  have same (x : Finset (Raw H d e)) : bit F j (writer x) = monomial F (portion e j) x := by
    have ok : j ∈ writer x ↔ portion e j ⊆ x := mem_filter.trans (and_iff_right (mem_univ _))
    simp [bit,monomial,ok]
  simp_rw [same]
  simpa [portion] using
    read_monomial F (id : Finset (Raw H d e) → _) (portion e j)

theorem sharp (H : Type*) [Fintype H] [DecidableEq H] (d e n : ℕ) :
    Local (bits F (id : Finset (Raw H d e) → _)) n
      (fun x h => decoder d ((writer x).disjSum h)) ↔ charge H d * (e+e) ≤ n := by
  refine ⟨fun cert => ?_,fun le => (polynomial_chart (decoder_degree d) (cheap H d e)).mono le⟩
  rw [← raw_size]
  apply isolate_top _ cert
  intro x eq
  have top : writer (H := H) (d := d) (e := e) univ = univ := by simp [writer]
  have z : ∀ a, decoder d ((writer x).disjSum a) = 0 := by
    intro a
    refine (congrFun eq a).trans ?_
    have v (T : Finset H) : value d T univ = 0 :=
      (value_zero ..).mpr (fun _ => subset_univ _)
    simp [top,decoder,v]
  apply eq_univ_of_forall
  rintro ⟨j,i⟩
  have y : j ∈ writer x := by rw [all_zero z]; exact mem_univ _
  exact (mem_filter.mp y).2 (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

end Groups
end Mettapedia.Combinatorics.WitnessRigidity.Access
