import Mettapedia.Combinatorics.WitnessRigidity.DisjointCosetsParity

/-!
# The endpoint where every row can be replaced

With full spark and no free rows the binary configuration has to
cover all columns, even those outside the selected minor.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights ReachableRows
open scoped Classical

variable {r : ℕ} {σ K H I J : Type*}

open LaminarMinors

variable [Field K] {A : Table r J (Poly σ K)}

theorem live {j : Fin r → J} (big : Large A) (hit : Attains A j) :
    minors A j ≠ 0 := by
  obtain ⟨g,p,gp,eq,h⟩ := hit
  obtain ⟨l,hl⟩ := big
  have ne := ne_zero_of_dvd_ne_zero hl (gp.1 l)
  rw [eq]
  apply mul_ne_zero ne
  intro zero
  rw [zero,support_zero,card_empty,mul_zero] at h
  exact Nat.factorial_ne_zero r h.symm

theorem transfer_spark {D : Table r J K} (big : Large A)
    (spark : ∀ l, Function.Injective l → minors A l ≠ 0)
    (sub : ∀ i, D i ∈ constants A) (good : Large D) :
    ∀ l, Function.Injective l → minors D l ≠ 0 := by
  let f : K →+* Poly σ K := C
  have h : Within (D.map f) A := sub
  obtain ⟨k,hk⟩ := good
  have hd : Large (D.map f) := by
    refine ⟨k,?_⟩
    rw [← map_minors,← map_zero f]
    exact (C_injective σ K).ne hk
  obtain ⟨d,e,ne,_,eq⟩ := h.ratio big hd
  intro l inj zero
  have cross := eq l
  rw [← map_minors,zero,map_zero,mul_zero] at cross
  exact mul_ne_zero ne (spark l inj) cross

variable {n : ℕ} [Fintype σ] [CharZero K] {U : σ → Set (Fin r × Fin n)}
  {j : Fin r → Fin n}

theorem endpoint (lam : Laminar U) (rect : Rectangles U) (big : Large (board K U))
    (spark : ∀ l, Function.Injective l → minors (board K U) l ≠ 0)
    (pos : 0 < r) (dim : WideMinors.count (board K U) = r)
    (hit : Attains (board K U) j) : Cube K r n := by
  obtain ⟨D,li,one,bits,sp⟩ := basis lam rect big pos dim hit
  have good : Large D :=
    ⟨j,basis_restrict li sp j (sees lam rect big dim hit id Function.injective_id)⟩
  have sub (i : Fin r) : D i ∈ constants (board K U) := by
    rw [← sp]
    exact Submodule.subset_span (Set.mem_range_self i)
  exact ⟨D,one,bits,transfer_spark big spark sub good⟩

theorem no_two {U : σ → Set (Fin 2 × Fin n)} {j : Fin 2 → Fin n} (width : 2 < n)
    (lam : Laminar U) (rect : Rectangles U) (big : Large (board K U))
    (spark : ∀ l, Function.Injective l → minors (board K U) l ≠ 0)
    (dim : WideMinors.count (board K U) = 2) (hit : Attains (board K U) j) : False := by
  have le := (endpoint lam rect big spark (by decide) dim hit).bound (by decide)
  omega

end Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
