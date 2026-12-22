import Mettapedia.Combinatorics.WitnessRigidity.TallyCode

/-!
# A rank bound with a contribution from hidden squares

For a sign centre of rank a on m sites choose k additional axes
killed by the derivative. Pairwise orthogonality and independent
quadratic values replace k factors of three by four. In particular
this recovers the derivative count at k = 0.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Tally
open Finset Module Cross Cross.Ternary
variable {I Y T : Type*} [AddCommGroup Y] [Module F Y] [Fintype I] [Fintype T]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {c : Word I}

variable [DecidableEq I] {D H : Finset I} {w b : I → Bool}

def modes (D H : Finset I) (i : I) : Mode :=
  if i ∈ D then .double else if i ∈ H then .square else .single

theorem price (ds : Disjoint D H) :
    (∏ i, rate (modes D H i)) =
      5 ^ D.card * (4 ^ H.card * 3 ^ (Fintype.card I - D.card - H.card)) := by
  have t (i : I) : rate (modes D H i) = if i ∈ D then 5 else if i ∈ H then 4 else 3 := by
    unfold modes
    split_ifs <;> rfl
  simp_rw [t]
  rw [prod_ite,prod_ite]
  have e : (univ.filter fun i : I => i ∉ D) = univ \ D := by ext; simp
  have f : ((univ \ D).filter fun i => i ∈ H) = H := by
    ext i
    exact ⟨fun h => (mem_filter.mp h).2,fun h =>
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun n => disjoint_left.mp ds n h⟩,h⟩⟩
  have s : H ⊆ univ \ D := fun i h => mem_sdiff.mpr
    ⟨mem_univ _,fun n => disjoint_left.mp ds n h⟩
  have u : ((univ \ D).filter fun i => i ∉ H) = (univ \ D) \ H := by ext; simp
  rw [e,f,u,filter_mem_eq_inter,univ_inter,prod_const,prod_const,prod_const,
      card_sdiff_of_subset s,card_sdiff_of_subset (subset_univ D),card_univ]

omit [Fintype I] in
theorem unused {J : Word I →ₗ[F] Y}
    (a : LinearIndependent F (join (first J c b) (second J c b) D))
    (h : ∀ i ∈ H, J (dir c (w i) i) = 0) :
    (∀ i ∈ H, spare c b i = dir c (w i) i) ∧ Disjoint D H := by
  have t (i) (v : i ∈ H) : spare c b i = dir c (w i) i := by
    have n : b i ≠ w i := by
      intro e
      apply a.ne_zero (Sum.inl i)
      change J (dir c (b i) i) = 0
      rw [e,h i v]
    have e : (!b i) = w i := by cases s : b i <;> cases u : w i <;> simp_all
    rw [spare,e]
  refine ⟨t,disjoint_left.mpr fun i u v => a.ne_zero (Sum.inr ⟨i,u⟩) ?_⟩
  change J (spare c b i) = 0
  rw [t i v,h i v]

def credit (m a k : ℕ) := 5 ^ (a-m) * (4 ^ k * 3 ^ (m-(a-m)-k))

theorem with_squares (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (g : signs c) (H : Finset I) (w : I → Bool)
    (h : ∀ i ∈ H, jacobian L B c (dir c (w i) i) = 0)
    (orth : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → crossTerm B (dir c (w i) i) (dir c (w j) j) = 0)
    (ind : LinearIndependent F (fun i : ↥H => B (dir c (w i) i) (dir c (w i) i))) :
    let N := (colours d L B).ncard
    let W := credit (Fintype.card I) (finrank F (jacobian L B c).range) H.card
    W ≤ N ^ 2 ∧ W + N ≤ N ^ 2 + 2 ^ H.card := by
  intro N W
  unfold W
  obtain ⟨b,D,a,e⟩ := basis sep g
  obtain ⟨t,ds⟩ := unused a h
  rw [credit,e,Nat.add_sub_cancel_left,← price ds]
  have inH (i : I) (u : modes D H i = .square) : i ∈ H := by
    unfold modes at u
    split_ifs at u
    assumption
  have inD (i : I) (u : modes D H i = .double) : i ∈ D := by
    unfold modes at u
    split_ifs at u
    assumption
  have size : Fintype.card (Squares (modes D H)) = H.card := by
    unfold Squares
    rw [Fintype.card_subtype]
    congr 1
    ext i
    exact ⟨fun u => inH i (mem_filter.mp u).2,fun u =>
      mem_filter.mpr ⟨mem_univ _,by
        have v : i ∉ D := fun n => disjoint_left.mp ds n u
        simp [modes,u,v]⟩⟩
  rw [← size]
  apply product d g b (modes D H) (distinct a inD)
  · intro i u
    rw [t i (inH i u),h i (inH i u)]
  · intro i j u v n
    rw [t i (inH i u),t j (inH j v)]
    exact orth i (inH i u) j (inH j v) n
  let f (i : Squares (modes D H)) : ↥H := ⟨i.val,inH i i.property⟩
  have inj : Function.Injective f :=
    fun _ _ z => Subtype.ext (congrArg (fun i : ↥H => i.val) z)
  have y (i : Squares (modes D H)) : spare c b i = dir c (w (f i)) (f i) := t _ (f i).property
  simp_rw [y]
  exact ind.comp f inj

end Mettapedia.Combinatorics.WitnessRigidity.Tally
