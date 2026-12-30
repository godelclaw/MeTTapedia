import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthPotential

/-!
# Simultaneous control of fan-out, including terms too large to fix
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {p : ℝ} {C : Finset W} {T : W → Pins I} {w d l : ℕ}

variable {B : K → Finset W} {k : K} {A H : ℝ}

variable [Fintype K] {R U : ℝ}

def pool (T : W → Pins I) (B : K → Finset W) (w l : ℕ) (s : Pins I) :=
  univ.filter (viable T B w l s)

@[simp] theorem mem_pool : k ∈ pool T B w l s ↔ viable T B w l s k := by
  simp [pool]

def carriers (T : W → Pins I) (B : K → Finset W) (w l : ℕ) (s : Pins I) (y : W) :=
  (pool T B w l s).filter fun k => y ∈ long T (B k) w s

theorem mem_carriers {y : W} :
    k ∈ carriers T B w l s y ↔ viable T B w l s k ∧ y ∈ long T (B k) w s := by
  rw [carriers,mem_filter,mem_pool]

theorem survivors {y : W} (h : Live q (T y)) :
    (pool T B w l (join q (T y))).card + (carriers T B w l q y).card ≤
      (pool T B w l q).card := by
  let M := pool T B w l
  let A := carriers T B w l q y
  have hd : Disjoint (M (join q (T y))) A := by
    refine disjoint_left.mpr fun k hk ha => ?_
    have he := (mem_long.mp (mem_carriers.mp ha).2).1
    exact (mem_pool.mp hk).excludes he (join_right h)
  rw [← card_union_of_disjoint hd]
  refine card_le_card (union_subset ?_ (filter_subset _ _))
  exact fun k hk => mem_pool.mpr ((mem_pool.mp hk).restrict (join_left q (T y)))

def Shared (T : W → Pins I) (B : K → Finset W) (w l : ℕ)
    (s q : Pins I) (R U : ℝ) :=
  ∀ y, R * (carriers T B w l q y).card ≤
    2*U*(fresh s (T y)).card*(pool T B w l q).card

theorem control (hr : 0 ≤ R) (hu : 1 ≤ U) (hk : log (Fintype.card K) ≤ U)
    (hm : ∀ q ∈ region s R, (pool T B w l q).Nonempty) :
    ∃ q ∈ region s R, Shared T B w l s q R U := by
  obtain ⟨q,hq,hb,ho⟩ := minimum hr hu hk hm
  let M := pool T B w l
  refine ⟨q,hq,?_⟩
  intro y
  by_cases hn : (carriers T B w l q y).Nonempty
  · obtain ⟨k,hk⟩ := hn
    have hl := (mem_long.mp (mem_carriers.mp hk).2).2.1
    have he := survivors (B := B) (w := w) (l := l) hl
    have hz : ((fresh s (join q (T y))).card : ℝ) ≤
        (fresh s q).card + ((fresh s (T y)).card : ℝ) := by exact_mod_cast fresh_join s q (T y)
    by_cases hc : 2*((fresh s (T y)).card : ℝ) ≤ R
    · have hp : join q (T y) ∈ region s R :=
        mem_region.mpr ⟨(join_left q (T y)).trans (mem_region.mp hq).1,by linarith⟩
      have hpos (u) (h : u ∈ region s R) : (0:ℝ) < (M u).card := by
        exact_mod_cast card_pos.mpr (hm u h)
      exact estimate_change (hpos _ hq) (hpos _ hp) (by exact_mod_cast he)
        hu hr hz (ho _ hp)
    have ht : R ≤ 2*U*(fresh s (T y)).card := by
      linarith only [hc,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (fresh s (T y)).card)]
    exact mul_le_mul ht (by exact_mod_cast (show (carriers T B w l q y).card ≤ (M q).card
      from by unfold M;omega)) (Nat.cast_nonneg _) (hr.trans ht)
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero]
  positivity

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
