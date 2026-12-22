import Mettapedia.Combinatorics.WitnessRigidity.RadoJoint

/-!
# Reserve dimension for a quota by adding unconstrained items
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module
variable {I J : Type*} {K : Type*} [Field K] {V : J → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
  [∀ j, FiniteDimensional K (V j)] [Fintype J]

abbrev Extras (b : J → ℕ) := Σ j, Fin (b j)

def reserve (A : ∀ j, I → Set (V j)) (b : J → ℕ) (j : J) :
    I ⊕ Extras b → Set (V j)
  | .inl i => A j i
  | .inr u => {_v | u.1 = j}

variable {A : ∀ j, I → Set (V j)} {q b : J → ℕ}

omit [Fintype J] in
theorem reserve_rank (j : J) (h : b j = finrank K (V j) - q j)
    (s : Finset (I ⊕ Extras b)) :
    min (q j) (size K (A j) s.toLeft) + #(s.toRight.filter (fun u => u.1 = j)) ≤
      size K (reserve A b j) s := by
  let T := s.toRight.filter (fun u => u.1 = j)
  have old : size K (A j) s.toLeft ≤ size K (reserve A b j) s := by
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro v ⟨i,a,r⟩
    exact hull_mem K (mem_toLeft.mp a) r
  change _ + #T ≤ _
  rcases T.eq_empty_or_nonempty with z|⟨u,t⟩
  · rw [z,card_empty,add_zero]
    exact (min_le_right ..).trans old
  have full : hull K (reserve A b j) s = ⊤ := by
    refine eq_top_iff.mpr (fun x _ => ?_)
    obtain ⟨a,r⟩ := mem_filter.mp t
    exact hull_mem K (mem_toRight.mp a) (show x ∈ reserve A b j (.inr u) from r)
  have cap : #T ≤ b j := by
    have sub : T ⊆ univ.image (fun i : Fin (b j) => (⟨j,i⟩ : Extras b)) := by
      rintro ⟨l,i⟩ a
      have e : l = j := (mem_filter.mp a).2
      subst l
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    simpa using (card_le_card sub).trans card_image_le
  unfold size at old ⊢
  rw [full,finrank_top] at old ⊢
  omega

theorem reserve_assign [Fintype I] (h : ∀ s, #s ≤ ∑ j, min (q j) (size K (A j) s))
    (eq : ∀ j, b j = finrank K (V j) - q j) : ∃ c, Assign K (reserve A b) c := by
  apply assign
  intro s
  have maps : Set.MapsTo (fun u : Extras b => u.1) (↑s.toRight : Set (Extras b)) (↑(univ : Finset J) : Set J) :=
    fun _ _ => mem_univ _
  rw [← card_toLeft_add_card_toRight (u := s),card_eq_sum_card_fiberwise maps]
  refine le_trans (Nat.add_le_add_right (h s.toLeft) _) ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => reserve_rank j (eq j) s

end Mettapedia.Combinatorics.WitnessRigidity.Rado
