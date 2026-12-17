import Mettapedia.Combinatorics.WitnessRigidity.CommonWeight

/-!
# Dimension accounting under a split

The filtration records how many table directions survive each order
requirement. Every vector lost on one branch keeps its full order on
the other. Adding the corresponding dimensions works if the part of
a higher-order vector confined to either branch has the same order
whenever that part still belongs to the space.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g : Finset ι → K} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule K (Finset ι → K)} {S : Finset (Finset ι)}

/-- The subspace satisfying the additional order requirement. -/
def level (V : Submodule K (Finset ι → K)) (m : ℕ) :=
  V ⊓ vanishing ι K m

theorem level_le (V : Submodule K (Finset ι → K)) (m : ℕ) : level V m ≤ V := inf_le_left

theorem level_mono (V : Submodule K (Finset ι → K)) (h : m ≤ r) :
    level V r ≤ level V m :=
  fun _ hf => ⟨hf.1,Vanishes.mono hf.2 h⟩

/-- An order that does not require cancellation between two pieces
when both pieces belong to V. -/
def Preserved (V : Submodule K (Finset ι → K)) (i : ι) (m : ℕ) :=
  ∀ b : Bool, ∀ u ∈ level V m, cut K i b u ∈ V → cut K i b u ∈ level V m

/-- Count dimension losses for an individual restriction. -/
noncomputable def loss (V : Submodule K (Finset ι → K)) (i : ι) (b : Bool) :=
  finrank K (V ⊓ LinearMap.ker (cut K i b) : Submodule K (Finset ι → K))

theorem count (V : Submodule K (Finset ι → K)) (i : ι) (b : Bool) :
    finrank K (V.map (cut K i b)) + loss V i b = finrank K V := rank_nullity V _

theorem retained (sub : U ≤ V) (ord : U ≤ vanishing ι K m) (i : ι) (b : Bool) :
    U ⊓ LinearMap.ker (cut K i (!b)) ≤ level (V.map (cut K i b)) m :=
  fun u hu => ⟨Submodule.mem_map.mpr ⟨u,sub hu.1,fixed hu.2⟩,ord hu.1⟩

theorem preserved_step (sub : U ≤ V) (ord : U ≤ vanishing ι K m)
    (ok : Preserved V i (m+1)) (b : Bool) :
    finrank K (level V (m+1)) + loss U i (!b) ≤
      finrank K (level (V.map (cut K i b)) m) +
      loss (level V (m+1)) i b + loss (level V (m+1)) i (!b) := by
  let A := (level V (m+1)).map (cut K i b)
  let B := U ⊓ LinearMap.ker (cut K i (!b))
  have a : A ≤ level (V.map (cut K i b)) m :=
    le_inf (Submodule.map_mono (level_le ..)) (lower (V := level V (m+1)) inf_le_right i b)
  have sup := Submodule.finrank_mono (sup_le a (show B ≤ _ from retained sub ord i b))
  have inf : A ⊓ B ≤ level V (m+1) ⊓ LinearMap.ker (cut K i (!b)) := by
    intro g hg
    obtain ⟨u,hu,e⟩ := Submodule.mem_map.mp hg.1
    exact ⟨e ▸ ok b u hu (e.symm ▸ sub hg.2.1),hg.2.2⟩
  have t : finrank K (A ⊓ B : Submodule K (Finset ι → K)) ≤
      loss (level V (m+1)) i (!b) := Submodule.finrank_mono inf
  have r := Submodule.finrank_sup_add_finrank_inf_eq A B
  have k : finrank K A + loss (level V (m+1)) i b = finrank K (level V (m+1)) :=
    count ..
  change finrank K (level V (m+1)) + finrank K B ≤ _
  omega

/-- A direction costs one, two, four or eight according to the last
threshold it meets. Dimensions are taken after all cancellations. -/
noncomputable def cost (V : Submodule K (Finset ι → K)) (m : ℕ) :=
  finrank K V + finrank K (level V m) +
  2 * finrank K (level V (m+1)) + 4 * finrank K (level V (m+2))

theorem cost_bound (d : finrank K V ≤ 3) (m : ℕ) :
    cost V m ≤ 12 + 4 * finrank K (level V (m+2)) := by
  have := Submodule.finrank_mono (level_le V m)
  have := Submodule.finrank_mono (level_le V (m+1))
  unfold cost
  omega

theorem cost_split (ord : V ≤ vanishing ι K m)
    (one : Preserved V i (m+1)) (two : Preserved V i (m+2))
    (top : finrank K (level V (m+3)) = 0) :
    2 * cost V (m+1) ≤ cost (V.map (cut K i false)) m + cost (V.map (cut K i true)) m := by
  have a (b) := count V i b
  have u (b) := preserved_step le_rfl ord one b
  have h : level V (m+1) ≤ vanishing ι K (m+1) := inf_le_right
  have v (b) := preserved_step (level_le V _) h two b
  have w (b) : loss (level V (m+2)) i (!b) ≤
      finrank K (level (V.map (cut K i b)) (m+2)) :=
    Submodule.finrank_mono (retained (level_le V _) inf_le_right i b)
  have a₀ := a false
  have a₁ := a true
  have u₀ := u false
  have u₁ := u true
  have v₀ := v false
  have v₁ := v true
  have w₀ := w false
  have w₁ := w true
  simp only [Bool.not_true,Bool.not_false] at u₀ u₁ v₀ v₁ w₀ w₁
  unfold cost
  change finrank K (level V (m+1+2)) = 0 at top
  change loss (level V (m+1+1)) i true ≤ _ at w₀
  change loss (level V (m+1+1)) i false ≤ _ at w₁
  rw [top]
  omega

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
