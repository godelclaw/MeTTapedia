import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureCost

/-!
# Each disclosed total order contributes one threshold per nonsingleton size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

variable {n : ℕ} {p q : Equiv.Perm (Fin n)} {s t : Finset (Fin n)}

def ranked (p : Equiv.Perm (Fin n)) := Respects (fun x y => p x ≤ p y)

def first (p : Equiv.Perm (Fin n)) (i : Fin n) :=
  (Iic i).map p.symm.toEmbedding

theorem mem_first (p : Equiv.Perm (Fin n)) (i x : Fin n) :
    x ∈ first p i ↔ p x ≤ i := by
  rw [first,mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    simpa using mem_Iic.mp hj
  intro h
  exact ⟨p x,mem_Iic.mpr h,p.symm_apply_apply _⟩

theorem first_size (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (first p i).card = i.val + 1 := by rw [first,card_map,Fin.card_Iic]

theorem shape_iff (R : (I → ℝ) → Prop) (s : Finset I) : s ∈ shapes R ↔ Visible R s :=
  (mem_filter.trans (and_iff_right (mem_univ _)))

theorem transversal_iff {X J : Type*} (f : X → J) (L : Finset J) (U : Finset X) :
    Transversal f L U ↔ (∀ j, (∃ x ∈ U, f x = j) ↔ j ∈ L) ∧ Set.InjOn f U := by
  simp only [Transversal,Finset.ext_iff,mem_image]

theorem ranked_shapes (p : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    s ∈ shapes (ranked p) ↔ ∃ i : Fin n, 0 < i.val ∧ s = first p i := by
  rw [shape_iff,ranked,ideal_iff]
  constructor
  · rintro ⟨hs,h⟩
    obtain ⟨x,hx,hm⟩ := exists_max_image s p (card_pos.mp (lt_trans Nat.zero_lt_one hs))
    have he : s = first p (p x) := by
      ext y
      rw [mem_first]
      exact ⟨hm y,fun hle => h y x hle hx⟩
    rw [he,first_size] at hs
    exact ⟨p x,by omega,he⟩
  rintro ⟨i,hi,rfl⟩
  refine ⟨by rw [first_size]; omega,?_⟩
  intro x y he hy
  exact (mem_first p i x).mpr (he.trans ((mem_first p i y).mp hy))

theorem ranked_levels (p : Equiv.Perm (Fin n)) :
    Transversal card (Icc 2 n) (shapes (ranked p)) := by
  rw [transversal_iff]
  constructor
  · intro k
    rw [mem_Icc]
    constructor
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨i,hi,rfl⟩ := (ranked_shapes p s).mp hs
      rw [first_size]
      omega
    intro hk
    let i : Fin n := ⟨k-1,by omega⟩
    exact ⟨first p i,(ranked_shapes p _).mpr ⟨i,by simp [i]; omega,rfl⟩,
      by rw [first_size]; simp [i]; omega⟩
  intro s hs t ht he
  obtain ⟨i,_,rfl⟩ := (ranked_shapes p s).mp hs
  obtain ⟨j,_,rfl⟩ := (ranked_shapes p t).mp ht
  rw [first_size,first_size] at he
  rw [show i = j from Fin.ext (Nat.add_right_cancel he)]

theorem same_first (he : shapes (ranked p) = shapes (ranked q))
    {i : Fin n} (hi : 0 < i.val) : first p i = first q i := by
  have hh : first p i ∈ shapes (ranked q) := by
    rw [← he]
    exact (ranked_shapes _ _).mpr ⟨i,hi,rfl⟩
  exact (ranked_levels q).2 hh ((ranked_shapes _ _).mpr ⟨i,hi,rfl⟩)
    (by rw [first_size,first_size])

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
