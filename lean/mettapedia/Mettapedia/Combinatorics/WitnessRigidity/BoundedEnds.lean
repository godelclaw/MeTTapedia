import Mettapedia.Combinatorics.WitnessRigidity.IsolationParity

/-!
# A short path is determined by its endpoints under exact-one validity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead Isolation LabelCover
open scoped Classical

noncomputable section

variable {K Y : Type*} [Fintype K] {F : K → Finset Y}
variable {U W : Finset K} {S T : Finset Y} {a D t n : ℕ} {i j k z : K} {x y : Y}


def Endpoints (F : K → Finset Y) (i z : K) (S : Finset Y) :=
  ∀ k, (S ∩ F k).card % 2 = ((if k = i then 1 else 0) + (if k = z then 1 else 0)) % 2

def Avoids (F : K → Finset Y) (W : Finset K) (S : Finset Y) :=
  ∀ x ∈ S, ∀ k ∈ W, x ∉ F k

structure PathSet (F : K → Finset Y) (U W : Finset K)
    (n : ℕ) (i z : K) (S : Finset Y) : Prop where
  last : z ∈ U
  size : S.card ≤ n
  parity : Endpoints F i z S
  free : Avoids F W S

omit [Fintype K] in
theorem PathSet.unique (h : PathSet F U W n i z S) (h' : PathSet F U W n i z T)
    (hf : IsolatesSmall F a) (ha : 2*n ≤ a) : S = T := by
  apply hf.parity (by have := h.size; have := h'.size;omega)
  funext k
  exact Fin.ext ((h.parity k).trans (h'.parity k).symm)

omit [Fintype K] in
theorem PathSet.nil (h : i ∈ U) : PathSet F U W 0 i i ∅ := by
  refine ⟨h,by simp,?_,by simp [Avoids]⟩
  intro k
  by_cases hk : k = i <;> simp [hk]

theorem Endpoints.step (h : Endpoints F j z S) (he : incident F y = {i,j})
    (hn : i ≠ j) (hy : y ∉ S) : Endpoints F i z (insert y S) := by
  intro k
  have hh := h k
  have hk : y ∈ F k ↔ k = i ∨ k = j := by rw [← mem_incident,he]; simp
  by_cases hu : y ∈ F k
  · have hs : insert y S ∩ F k = insert y (S ∩ F k) := by
      ext u
      by_cases he : u = y <;> simp [he,hu]
    rw [hs,card_insert_of_notMem (fun h => hy (mem_inter.mp h).1)]
    rcases hk.mp hu with rfl|rfl
    · simp only [ite_eq_right hn,ite_true] at hh ⊢
      omega
    · simp only [ite_eq_right (Ne.symm hn),ite_true] at hh ⊢
      omega
  have hs : insert y S ∩ F k = S ∩ F k := by
    ext u
    by_cases he : u = y <;> simp [he,hu]
  have hw := mt hk.mpr hu
  rw [hs,ite_eq_right (fun h => hw (.inl h))]
  rwa [ite_eq_right (fun h => hw (.inr h))] at hh

theorem PathSet.step (h : PathSet F U (insert i W) n j z S)
    (he : incident F y = {i,j}) (hn : i ≠ j) (hi : i ∉ W) (hj : j ∉ W) :
    PathSet F U W (n+1) i z (insert y S) := by
  have hy : y ∉ S := fun hs =>
    h.free y hs i (mem_insert_self _ _) (mem_incident.mp (by rw [he];simp))
  refine ⟨h.last,(card_insert_le _ _).trans (Nat.add_le_add_right h.size _),
    h.parity.step he hn hy,?_⟩
  intro x hx k hk
  rcases mem_insert.mp hx with rfl|hx
  · rw [← mem_incident,he]
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> contradiction
  exact h.free _ hx k (mem_insert_of_mem hk)

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
