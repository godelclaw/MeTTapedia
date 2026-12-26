import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutRoute

/-!
# Exact maximum rank for split matrix products

The layers have the form A_i(x) + B_i(y). There is no restriction
on computation within either side or on reuse of its inputs. The
example attaining the bound uses only zero and one as local entries.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical

namespace Chain
variable {n : ℕ} {V K : Type*}
variable {A B : Type*} [Fintype V] [DecidableEq V] [Field K]

def productEntry (a b : V) (M : A → Fin (n+1) → Matrix V V K)
    (N : B → Fin (n+1) → Matrix V V K) : Matrix A B K :=
  of fun x y => (List.ofFn fun i => M x i + N y i).prod a b

def entries (M : A → Fin (n+1) → Matrix V V K) (x : A) (i : Fin (n+1)) (e : V × V) :=
  M x i e.1 e.2

theorem product_eq (a b : V) (M : A → Fin (n+1) → Matrix V V K)
    (N : B → Fin (n+1) → Matrix V V K) :
    productEntry a b M N =
      evaluate (indicator K (graph (complete a b (fun _ => univ))).valid) (entries M) (entries N) := by
  ext x y
  simp only [productEntry, evaluate, of_apply, entry, indicator, ite_mul, one_mul, zero_mul,
    ← sum_filter]
  apply sum_bij (fun g _ => route a b g)
  · intro g _
    exact mem_filter.mpr ⟨mem_univ _,route_valid _ _ _⟩
  · intro g _ h _ e
    funext j
    rw [← route_out a b g j, e, route_out]
  · intro p hp
    exact ⟨_,mem_univ _,of_valid (mem_filter.mp hp).2⟩
  · intro g _
    simp [entries]

theorem product_bound [Fintype B] (a b : V) (M : A → Fin (n+1) → Matrix V V K)
    (N : B → Fin (n+1) → Matrix V V K) :
    (productEntry a b M N).rank ≤ 2 * (Fintype.card V + 1)^n := by
  rw [product_eq]
  have h := rank_bound (complete_within a b (fun _ => univ)) (entries M) (entries N)
  simpa [add_comm] using h

noncomputable def points (K : Type*) [Field K] (n : ℕ) (u : Part (Fin (n+1)) (V × V))
    (i : Fin (n+1)) : Matrix V V K := of fun v w => grid K u i (v,w)

theorem product_attained (K : Type*) [Field K] (a b : V) (n : ℕ) :
    (productEntry a b (points K n) (points K n)).rank = 2 * (Fintype.card V + 1)^n := by
  rw [product_eq]
  exact uniform_rank K a b n

omit [Fintype V] in
theorem points_boolean (K : Type*) [Field K] (u : Part (Fin (n+1)) (V × V))
    (i : Fin (n+1)) (v w : V) :
    points K n u i v w = 0 ∨ points K n u i v w = 1 := by
  by_cases e : u i = some (v,w) <;> simp [points,grid,e]

end Chain

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
