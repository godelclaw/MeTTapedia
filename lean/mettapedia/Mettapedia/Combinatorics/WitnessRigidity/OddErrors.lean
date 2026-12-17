import Mettapedia.Combinatorics.WitnessRigidity.LiftErrors

/-!
# Sharpness for every odd number of conference sections

On the survivors of one test per block, a second signal
distinguishes goodness from either of the two remaining
triples. A sum of three such signals vanishes exactly when
they agree. A common block can enforce this agreement for
all pairs at once.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ConferenceSection

open Observation

variable {J : Type*} [Fintype J] [DecidableEq J] {k : ℕ}

abbrev Linked (k : ℕ) := Option (Bool × Fin k)

def countAt (c : ℕ) (j : J) (x : Finset (J × Site)) := equation c (Observation.row x j)

def link (e : Linked k ≃ J) : J ⊕ Fin k → Finset (J × Site) → F
  | .inl j => countAt left j
  | .inr i => fun x => countAt cross (e none) x +
      countAt cross (e (some (false,i))) x + countAt cross (e (some (true,i))) x

theorem count_degree (c : ℕ) (j : J) : DegreeLE (countAt c j) 2 :=
  row_degree j (equation_degree c)

theorem link_degree (e : Linked k ≃ J) (a : J ⊕ Fin k) : DegreeLE (link e a) 2 := by
  cases a with
  | inl j => exact count_degree _ _
  | inr i =>
    unfold link
    exact (((count_degree _ _).cost.add (count_degree _ _).cost).add (count_degree _ _).cost).degree

omit [Fintype J] in
theorem link_valid (e : Linked k ≃ J) (x) (h : copies x) : satisfies tie (link e) x := by
  have good (j) := (left_cross _).mp (h j)
  refine ⟨(tied x).mpr (fun j => (good j).1),?_⟩
  rintro (j|i)
  · exact (good j).2.1
  simp only [link,countAt,(good _).2.2,add_zero]

theorem three_agree (a b c : F) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (sum : a + b + c = 0) : b = a ∧ c = a := by
  revert a b c
  decide +kernel

omit [Fintype J] in
theorem link_agree (e : Linked k ≃ J) (x) (h : satisfies tie (link e) x)
    (j : J) : countAt cross j x = countAt cross (e none) x := by
  have binary (i) := cross_binary ((tied x).mp h.1 i) (h.2 (.inl i))
  obtain ⟨_|⟨b,i⟩,rfl⟩ := e.surjective j
  · rfl
  have he := three_agree _ _ _ (binary (e none)) (binary (e (some (false,i))))
    (binary (e (some (true,i)))) (h.2 (.inr i))
  cases b
  · exact he.1
  exact he.2

def unwanted (b : Bool) := if b then rejected 19 else rejected 0

theorem link_reject (e : Linked k ≃ J) (x) (h : x ∈ extras (satisfies tie (link e))) :
    ∃ b : J → Bool, x = flatten (fun j => unwanted (b j)) := by
  classical
  obtain ⟨_,ok,miss⟩ := mem_filter.mp h
  have ne : countAt cross (e none) x ≠ 0 := by
    intro z
    apply miss
    intro j
    exact (left_cross _).mpr ⟨(tied x).mp ok.1 j,ok.2 (.inl j),(link_agree e x ok j).trans z⟩
  have eq (j) : ∃ b, Observation.row x j = unwanted b := by
    rcases (best_single _).mp ⟨(tied x).mp ok.1 j,ok.2 (.inl j)⟩ with u|u|u
    · exact (ne ((link_agree e x ok j).symm.trans (cross_good u))).elim
    · exact ⟨false,u⟩
    exact ⟨true,u⟩
  choose b hb using eq
  exact ⟨b,by rw [← funext hb,flatten_row]⟩

theorem link_sharp (e : Linked k ≃ J) :
    (extras (satisfies tie (link e))).card = 2^Fintype.card J := by
  have card : Fintype.card J = 2*k+1 := by
    rw [← Fintype.card_congr e]; simp [Linked]
  have budget : 2 * Fintype.card (J ⊕ Fin k) < 3 * Fintype.card J := by
    rw [Fintype.card_sum,Fintype.card_fin]; omega
  have lower := extra_lower tie (link e) tie_linear (link_degree e) (link_valid e) budget
  have neq : ¬ Even (Fintype.card J) := by rw [Nat.even_iff]; omega
  rw [floorCount,ite_eq_right neq,one_mul] at lower
  refine le_antisymm ?_ lower
  have sub : extras (satisfies tie (link e)) ⊆
      univ.image (fun b : J → Bool => flatten (fun j => unwanted (b j))) := by
    intro x h
    obtain ⟨b,hb⟩ := link_reject e x h
    exact mem_image.mpr ⟨b,mem_univ _,hb.symm⟩
  simpa [Fintype.card_fun] using (card_le_card sub).trans card_image_le

/-- With one fewer than the optimum, this system attains the lower bound. -/
theorem one_short (size : Fintype.card J = 2*k+1) :
    ∃ q : Fin (3*k+1) → Finset (J × Site) → F, (∀ i, DegreeLE (q i) 2) ∧
      (∀ x, copies x → satisfies tie q x) ∧
      (extras (satisfies tie q)).card = 2^Fintype.card J := by
  let e : Linked k ≃ J := Fintype.equivOfCardEq (by simp [Linked,size])
  let a : Fin (3*k+1) ≃ (J ⊕ Fin k) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin,size]; omega)
  refine ⟨fun i => link e (a i),fun i => link_degree _ _,
    fun x hx => ⟨(link_valid e x hx).1,fun i => (link_valid e x hx).2 _⟩,?_⟩
  have eq : satisfies tie (fun i => link e (a i)) = satisfies tie (link e) := by
    funext x
    exact propext (and_congr_right fun _ => show
      (∀ i, link e (a i) x = 0) ↔ ∀ i, link e i x = 0 from
        ⟨fun h i => by simpa using h (a.symm i),fun h _ => h _⟩)
  rw [eq]
  exact link_sharp e

end ConferenceSection

end Mettapedia.Combinatorics.WitnessRigidity
