import Mettapedia.Combinatorics.WitnessRigidity.PriorityColumns

/-!
# A shared rank correction for arbitrarily many fields

Each new separation costs one rank in some field. Every time
the ceiling log of the number of oriented columns increases,
all fields pay. Reserve all but one of those simultaneous gains.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {J : Type*} [Fintype J] [DecidableEq J] {a x y : Finset J}
  {D E : Set (Finset J)} {i j : Option J}
variable {T : Type*} [Fintype T] {K : T → Type*} [∀ t, Field (K t)]

noncomputable def affineRank (L : Type*) [Field L] (D : Set (Finset J)) :=
  rankOn (space L (terms J 1)) D

theorem affineRank_mono (L : Type*) [Field L] (sub : D ⊆ E) :
    affineRank L D ≤ affineRank L E := by
  let V := space L (terms J 1)
  have c : Chain (fun (_ : ℕ) (_ : Finset J) => False) E ∅ := by simp [Chain]
  simpa [affineRank,V] using c.gap (V := V) (Subset.refl _) (by simp [Certifies])
    sub (by simp)

theorem Separates.rise {L : Type*} [Field L] (h : Separates L D x) :
    affineRank L D < affineRank L (insert x D) := by
  obtain ⟨f,lin,ne,z⟩ := h
  let B (_ : ℕ) y := f y ≠ 0
  have c : Chain B (insert x D) {0} := by
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨x,Or.inl rfl,ne,by simp⟩
  have cert : Certifies (space L (terms J 1)) B (insert x D) {0} := by
    rw [term_space]
    exact fun _ _ _ _ b => ⟨f,Observation.power_one.mpr lin,b,fun _ _ ok => not_not.mp ok⟩
  have le := c.gap (Subset.refl _) cert (Set.subset_insert x D)
    (fun _ _ y hy => not_not.mpr (z _ hy))
  rw [card_singleton,add_comm] at le
  exact le

noncomputable def totalRank (K : T → Type*) [∀ t, Field (K t)] (D : Set (Finset J)) :=
  ∑ t, affineRank (K t) D

noncomputable def reserve (T : Type*) [Fintype T] (a : Finset J) (D : Set (Finset J)) :=
  (Fintype.card T - 1) * levels a D

theorem totalRank_step (K : T → Type*) [∀ t, Field (K t)] (a x : Finset J) (D : Set (Finset J))
    {m : ℕ} (hm : m ≤ 1) (pay : 0 < m → ∃ t, Separates (K t) D x) :
    totalRank K D + reserve T a (insert x D) + m ≤
      totalRank K (insert x D) + reserve T a D := by
  rcases le_or_gt (levels a (insert x D)) (levels a D) with l | l
  · have le : reserve T a (insert x D) ≤ reserve T a D := Nat.mul_le_mul_left _ l
    have mono : ∀ t ∈ (univ : Finset T),
        affineRank (K t) D ≤ affineRank (K t) (insert x D) :=
      fun t _ => affineRank_mono (K t) (Set.subset_insert _ _)
    by_cases b : 0 < m
    · obtain ⟨t,s⟩ := pay b
      have p : totalRank K D < totalRank K (insert x D) := sum_lt_sum mono ⟨t,mem_univ _,s.rise⟩
      omega
    have p : totalRank K D ≤ totalRank K (insert x D) := sum_le_sum mono
    omega
  have p : totalRank K D + Fintype.card T ≤ totalRank K (insert x D) := by
    have all := sum_le_sum (s := univ) (fun (t : T) _ =>
      Nat.succ_le_of_lt (split_separates (K t) l).rise)
    simpa [totalRank,sum_add_distrib] using all
  have le := Nat.mul_le_mul_left (Fintype.card T - 1) (levels_insert a x D)
  rw [mul_add,mul_one] at le
  unfold reserve
  by_cases b : 0 < m
  · obtain ⟨t,_⟩ := pay b
    have := Fintype.card_pos_iff.mpr (show Nonempty T from ⟨t⟩)
    omega
  omega

theorem totalRank_mono (K : T → Type*) [∀ t, Field (K t)] (a : Finset J) (sub : D ⊆ E) :
    totalRank K D + reserve T a E ≤ totalRank K E + reserve T a D := by
  apply (Set.toFinite E).induction_to
    (C := fun s => totalRank K D + reserve T a s ≤ totalRank K s + reserve T a D) D sub le_rfl
  intro s ss ih
  obtain ⟨x,hx⟩ := Set.exists_of_ssubset ss
  have h := totalRank_step K a x s (m := 0) (by decide) (by simp)
  exact ⟨x,hx,by omega⟩

theorem totalRank_strict (a : Finset J) (sub : D ⊆ E) (hx : x ∈ E)
    (s : ∃ t, Separates (K t) D x) :
    totalRank K D + reserve T a E < totalRank K E + reserve T a D := by
  have h := totalRank_step K a x D (m := 1) le_rfl (fun _ => s)
  have p := totalRank_mono K a (Set.insert_subset hx sub)
  omega

theorem totalRank_min (K : T → Type*) [∀ t, Field (K t)] (ha : a ∈ D) :
    Fintype.card T + reserve T a D ≤ totalRank K D := by
  have h := totalRank_mono K a (Set.singleton_subset_iff.mpr ha)
  have eq : reserve T a {a} = 0 := by simp [reserve,levels_singleton]
  rw [eq,add_zero] at h
  apply le_trans _ h
  apply Nat.add_le_add_right
  have p (t : T) : 1 ≤ affineRank (K t) ({a} : Set (Finset J)) := by
    apply rankOn_pos (Set.mem_singleton a)
    rw [term_space]
    exact Observation.constant _
  simpa [totalRank] using sum_le_sum (s := univ) (fun t _ => p t)

theorem totalRank_univ (K : T → Type*) [∀ t, Field (K t)] :
    totalRank K (Set.univ : Set (Finset J)) = Fintype.card T * (1 + Fintype.card J) := by
  simp [totalRank,affineRank,term_rank,linear_size]

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
