import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingDecode

/-!
# Separate prices on the two ends of each local matching
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def target (b : I → Tri) (f : I → Bool) : I → Tri :=
  fun i => if f i then next (b i) else b i

omit [Fintype I] [DecidableEq I] in
theorem target_eq {r c : Word I} (h : live r c) : target (index r) (cross r c) = index c := by
  funext i
  simp only [target,index,cross,decide_eq_true_eq]
  exact (location _ _ (h i)).symm

omit [DecidableEq I] in
theorem on_support (r c : Word I) (h : live r c) (s : K) :
    power (seed s) I r c = ∏ i, if cross r c i then s else 1 := by
  apply Finset.prod_congr rfl
  intro i _
  simp [seed_apply,h i,cross]

omit [DecidableEq I] in
theorem off_support (r c : Word I) (h : ¬ live r c) (s : K) :
    power (seed s) I r c = 0 := by
  unfold live at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact Finset.prod_eq_zero (mem_univ i) (by simp [seed_apply,hi])

/-- The nonzero row and column factors may depend on the entire word. -/
theorem sparse_rank (s : K) (price : (I → Tri) → (I → Bool) → K)
    (a b : (I → Tri) → K) (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (h : ∀ j f, price j f = a j * (∏ i, if f i then s else 1) * b (target j f)) :
    (sparse price).rank = (power (seed s) I).rank := by
  apply scaled _ _ (fun r => a (index r)) (fun c => b (index c))
    (fun _ => ha _) (fun _ => hb _)
  intro r c
  by_cases e : live r c
  · simp only [sparse_apply,e,↓reduceIte,h,on_support r c e,target_eq e]
  simp [sparse_apply,e,off_support r c e]

theorem dense_rank (s : K) (u : (I → Tri) → Bool → K)
    (a b : (I → Tri) → K) (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hu : ∀ j, u j false ≠ 0) (diff : ∀ j, u j true ≠ u j false)
    (B : Matrix (Word I) (Word I) K)
    (h : ∀ r c, B r c = u (index (source r c)) (change r c) *
      (a (index (source r c)) * (∏ i, if cross (source r c) c i then s else 1) * b (index c))) :
    B.rank = (power (seed s) I).rank := by
  let price := fun j (f : I → Bool) => a j * (∏ i, if f i then s else 1) * b (target j f)
  refine Eq.trans (decode_rank price u hu diff B ?_) (sparse_rank s price a b ha hb (fun _ _ => rfl))
  intro r c
  simp only [h,price,target_eq (selected r c)]

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
