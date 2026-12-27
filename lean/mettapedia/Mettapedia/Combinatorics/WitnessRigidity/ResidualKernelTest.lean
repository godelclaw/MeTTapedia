import Mettapedia.Combinatorics.WitnessRigidity.ResidualKernelCover

/-!
# Identification with the weighted linear test on permutation coefficients
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
open Matrix Finset EdgeRank SubsetTest Equiv
open scoped Classical

variable {K V D R : Type*} [Field K] [Fintype V] [DecidableEq V] [Fintype D]
  [DecidableEq D] [CommRing R] {p t d : ℕ}

open Sum

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem compatible (I J : Slice V t) (f : D → V) :
    Allowed I.val J.val f ↔ Function.Injective (Sum.elim (assign I J) f) := by
  rw [Allowed,Sum.elim_injective,assign_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i j
    cases i with
    | inl i => exact fun e => h.1 j (e ▸ pick_mem I i)
    | inr i => exact fun e => h.2 j (e ▸ pick_mem J i)
  intro h
  constructor
  · intro i hi
    obtain ⟨j,hj⟩ := pick_surj hi
    exact h (inl j) i hj
  intro i hi
  obtain ⟨j,hj⟩ := pick_surj hi
  exact h (inr j) i hj

variable (e : Frame V t d)

def rest (q : Perm V) (i : Fin d) := q (e (inr i))

omit [Fintype V] [DecidableEq V] in
theorem whole (I J : Slice V t) (q : Perm V) (h : Agrees e q I J) :
    Sum.elim (assign I J) (rest e q) = q ∘ e := by
  funext i
  cases i with
  | inl i => exact (h i).symm
  | inr i => rfl

theorem on_fiber (I J : Slice V t) (b : (Fin d → V) → K) :
    (∑ q : Perm V, if Agrees e q I J then b (rest e q) else 0) =
      ∑ f, if Allowed I.val J.val f then b f else 0 := by
  rw [← sum_filter,← sum_filter]
  refine sum_bij (fun q _ => rest e q) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q h
    refine mem_filter.mpr ⟨mem_univ _,(compatible I J _).mpr ?_⟩
    rw [whole e I J q (mem_filter.mp h).2]
    exact q.injective.comp e.injective
  · intro q h r k eq
    have same := (whole e I J q (mem_filter.mp h).2).symm.trans
      ((congrArg (Sum.elim (assign I J)) eq).trans (whole e I J r (mem_filter.mp k).2))
    exact Equiv.ext (fun v => by obtain ⟨i,rfl⟩ := e.surjective v; exact congrFun same i)
  intro f hf
  let g := Sum.elim (assign I J) f
  let u := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(compatible _ _ _).mp (mem_filter.mp hf).2,Fintype.card_congr e⟩)
  let q := e.symm.trans u
  have move (i : Pair t ⊕ Fin d) : q (e i) = g i := by
    change u (e.symm (e i)) = g i
    rw [e.symm_apply_apply]
    rfl
  exact ⟨q,mem_filter.mpr ⟨mem_univ _,fun i => move (inl i)⟩,funext fun i => move (inr i)⟩

def pad (B : Fin d → V → K) (i : V) := Sum.elim (fun _ => fun _ => (1 : K)) B (e.symm i)

theorem identification (B : Fin d → V → K) :
    linear (fun I J q => weight e K I J q * product (pad e B) q) (signValue K) = matrix t B := by
  ext I J
  obtain eq := on_fiber e I J (fun f => ∏ i, B i (f i))
  refine Eq.trans ?_ eq
  rw [linear,of_apply]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : Agrees e q I J
  · simp only [weight,h,↓reduceIte]
    rw [mul_right_comm,signs_square,one_mul,product,blocks e]
    simp [pad,rest]
  simp [weight,h]

end Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
