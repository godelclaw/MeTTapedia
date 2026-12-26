import Mettapedia.Combinatorics.WitnessRigidity.EdgeLayerWidth

/-!
# Sharp widths with one common layer

Two rows permit exactly 2(n-2)! columns. Three rows permit exactly
3(n-3)! columns. The examples have no repeated label anywhere.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
open Equiv Finset Matrix

namespace Base

noncomputable def perm4 (f : Fin 4 → Fin 4) (ok : ∀ i j, f i = f j → i = j) : Perm (Fin 4) :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun _ _ e => ok _ _ e)

noncomputable def pair (i j : Fin 2) : Perm (Fin 4) :=
  !![perm4 ![0,1,2,3] (by decide),
     perm4 ![2,3,0,1] (by decide);
     perm4 ![1,0,2,3] (by decide),
     perm4 ![3,2,0,1] (by decide)] i j

noncomputable def triple (i j : Fin 3) : Perm (Fin 4) :=
  !![perm4 ![0,1,2,3] (by decide),
     perm4 ![3,0,2,1] (by decide),
     perm4 ![1,0,2,3] (by decide);
     perm4 ![0,1,3,2] (by decide),
     perm4 ![3,1,0,2] (by decide),
     perm4 ![1,0,3,2] (by decide);
     perm4 ![0,2,3,1] (by decide),
     perm4 ![3,2,0,1] (by decide),
     perm4 ![1,2,0,3] (by decide)] i j

def profile (k : ℕ) (x : Fin k × Fin k) : ℚ :=
  if 0 < x.2.val ∧ x.2 ≤ x.1 then 1 else 0

theorem pair_seed : Seed pair {0,1} := by
  constructor
  · decide +kernel
  · decide +kernel
  · let M := mixed (layers pair) 0 0
    have eq : ∀ (i : Fin 2 × Fin 2) (x : Fin 4 × Fin 4), M i x =
        profile 2 i * M (1,1) x := by
      simp only [Prod.forall]
      decide +kernel
    apply (mixed_small_iff 0 0).mp
    have e : M = vecMulVec (profile 2) (M (1,1)) := Matrix.ext eq
    change M.rank ≤ 1
    rw [e]
    exact rank_vecMulVec_le _ _

theorem triple_seed : Seed triple {1,2,3} := by
  constructor
  · decide +kernel
  · decide +kernel
  · let M := mixed (layers triple) 0 0
    have eq : ∀ (i : Fin 3 × Fin 3) (x : Fin 4 × Fin 4), M i x =
        profile 3 i * M (1,1) x := by
      simp only [Prod.forall]
      decide +kernel
    apply (mixed_small_iff 0 0).mp
    have e : M = vecMulVec (profile 3) (M (1,1)) := Matrix.ext eq
    change M.rank ≤ 1
    rw [e]
    exact rank_vecMulVec_le _ _

end Base

variable {n w : ℕ}

theorem two_width (h : 4 ≤ n) : Realized 2 n w ↔ w ≤ 2 * (n-2).factorial := by
  refine ⟨Realized.two, fun le => Base.pair_seed.width 0 (by simpa using h) ?_⟩
  simpa using le

theorem three_width (h : 4 ≤ n) : Realized 3 n w ↔ w ≤ 3 * (n-3).factorial := by
  refine ⟨fun p => p.three h, fun le => Base.triple_seed.width 0 (by simpa using h) ?_⟩
  simpa using le

end Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
