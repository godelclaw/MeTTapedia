import Mettapedia.Combinatorics.WitnessRigidity.LabelResample

/-!
# The exact threshold for maps drawn from a collision-bounded family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K T : Type*}

def groups (w : K → Shuffle T) (y : K × T × T) := bucket (w y.1) y.2

variable [Fintype K] [Fintype T]

theorem groups_pair (ht : 2 ≤ Fintype.card T) {y z : K × T × T} (hy : y ≠ z)
    (a b : Option T) :
    (Fintype.card T + 1)^2 * (∑ w : K → Shuffle T,
      tick (groups w y = a) * tick (groups w z = b)) = Fintype.card (K → Shuffle T) := by
  obtain ⟨j,y⟩ := y
  obtain ⟨k,z⟩ := z
  by_cases hj : j = k
  · subst k
    have hh : y ≠ z := fun e => hy (by rw [e])
    exact marginal j _ (bucket_pair ht hh a b)
  exact pair_count hj _ _ (bucket_uniform y a) (bucket_uniform z b)

theorem groups_regular (ht : 2 ≤ Fintype.card T) :
    Regular (groups (K := K) (T := T)) (Fintype.card T) := by
  constructor
  · intro y a
    exact marginal y.1 _ (bucket_uniform y.2 a)
  · intro y z h a
    exact (groups_pair ht h a a).le

def groupFilter (T : Type*) [Fintype T] (j : K) :=
  univ.filter (fun y : K × T × T => y.1 = j)

theorem groups_fails (w : K → Shuffle T) (d : K × T × T) :
    ¬ Complete (groups w) (groupFilter T) d := by
  intro h
  obtain ⟨y,hy,_,he⟩ := h d.1 (mem_filter.mpr ⟨mem_univ _,rfl⟩) ((w d.1).2 none)
  unfold groups at he
  rw [(mem_filter.mp hy).2] at he
  exact unused _ _ he

/-- All columns attain the single-column loss simultaneously. -/
theorem groups_exact (T K : Type*) [Fintype T] [Fintype K] :
    (∑ p : (K → Shuffle T) × (K × T × T),
      tick (¬ Complete (groups p.1) (groupFilter T) p.2)) =
      Fintype.card (K → Shuffle T) * (Fintype.card K * (Fintype.card T)^2) := by
  simp [tick_true (groups_fails _ _),Fintype.card_prod,sq]

theorem above_threshold {Ω Y L : Type*} [Fintype Ω] [Nonempty Ω] [Fintype L]
    {g : Ω → Y → L} {t : ℕ} (h : Collisions g) (ht : 2 ≤ t) (hq : Fintype.card L = t+1)
    (U : Finset Y) (F : K → Finset Y) (hu : Fintype.card K * t^2 < U.card) :
    ∃ w d, d ∈ U ∧ Complete (g w) F d := by
  obtain ⟨w,hw⟩ := h.reserve ht hq U F
  obtain ⟨d,hd⟩ := card_pos.mp
    (show 0 < (U.filter (Complete (g w) F)).card by omega)
  exact ⟨w,d,mem_filter.mp hd⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
