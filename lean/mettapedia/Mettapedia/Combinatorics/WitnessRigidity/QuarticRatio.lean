import Mettapedia.Combinatorics.WitnessRigidity.QuarticOpposite
import Mettapedia.Combinatorics.WitnessRigidity.RatioClasses

/-!
# Three constant ratios suffice in rank three

The selected columns need only be dependent and pairwise
nonparallel. In particular no spanning hypothesis is required to
transport a ratio back from the projection onto four columns.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent
open Matrix Laurent.Cycle

variable {Γ I J R : Type*} [AddCommGroup Γ] [Fintype I]

theorem singular_of_solutions [UniqueSums Γ] {c : I → Pol Γ} {v : Fin 4 → I → Γ}
    (sol : ∀ i, Solves c (v i)) (nz : ∃ k, c k ≠ 0)
    {e : Fin 4 → I} (bij : Function.Bijective e) :
    (matrix (fun i j => v i (e j))).det = 0 := by
  let m := matrix (fun i j => v i (e j))
  let p := algebraMap (Pol Γ) (Frac Γ)
  let x j := p (c (e j))
  have ker : m *ᵥ x = 0 := by
    funext i
    have eq : ∑ j, c (e j) * X (v i (e j)) = 0 :=
      (Equiv.sum_comp (Equiv.ofBijective e bij) (fun k => c k * X (v i k))).trans (sol i)
    simp only [mulVec, dotProduct, m, matrix, of_apply, x, term, Pi.zero_apply]
    simpa only [p, map_sum, map_mul, map_zero, mul_comm] using congrArg p eq
  by_contra det
  obtain ⟨k,hk⟩ := nz
  obtain ⟨j,rfl⟩ := bij.2 k
  apply hk
  apply IsFractionRing.injective (Pol Γ) (Frac Γ)
  rw [map_zero]
  exact congrFun (eq_zero_of_mulVec_eq_zero det ker) j

variable [LinearOrder Γ] [IsOrderedAddMonoid Γ]

theorem Split.three {c : I → Pol Γ} {a b s t : I} (h : Split c a b s t)
    (law : Law c) {w : R → I → Γ} (sol : ∀ r, Solves c (w r)) :
    Three (fun r => w r ∘ Split.order a b s t) := by
  apply Conditions.three
  constructor
  · intro r
    obtain ⟨i,j,p,n,e⟩ := law.cross (sol r)
    have pi : i = a ∨ i = b := by
      have := h.all i
      have := distinct p h.ns
      have := distinct p h.nt
      tauto
    have nj : j = s ∨ j = t := by
      have := h.all j
      have := (distinct h.pa n).symm
      have := (distinct h.pb n).symm
      tauto
    rcases pi with rfl | rfl <;> rcases nj with rfl | rfl
    · exact ⟨0,e⟩
    · exact ⟨3,e.symm⟩
    · exact ⟨1,e.symm⟩
    · exact ⟨2,e⟩
  · exact fun r => h.strict law (sol r)
  · exact fun r q => h.unique law (sol r) (sol q)
  · intro f
    let e := Split.order a b s t
    exact singular_of_solutions (v := fun i j => w (f i) j - w (f i) (e i))
      (fun i => (sol (f i)).move _) law.nontrivial h.bijective

variable [Fintype J] [Finite R] {u : R → J → Γ}

omit [Fintype I] in
theorem of_tests {s : Fin 4 → J} {a : Fin 4 → Γ}
    (sep : Distinct (matrix u) s) (h : Three (observe u s a)) :
    ByRatio (matrix u) 3 := by
  obtain ⟨tests,cover⟩ := h
  choose tag hit using cover
  refine ⟨tag,fun i _ => ?_⟩
  let t := tests i
  let d := t.value - (a t.left - a t.right)
  have tied (r) (e : tag r = i) :
      matrix u r (s t.left) = term d * matrix u r (s t.right) := by
    have v := hit r
    rw [e] at v
    change (u r (s t.left) + a t.left) - (u r (s t.right) + a t.right) = t.value at v
    rw [add_sub_add_comm] at v
    exact term_ratio (eq_sub_of_add_eq v)
  exact ⟨⟨s t.left,s t.right,sep _ _ t.apart,term d,tied⟩,sep.drop t.apart (term d) tied⟩

omit [Fintype I] in
theorem three_selected {s : Fin 4 → J} (apart : Distinct (matrix u) s)
    (low : ((matrix u).submatrix id s).rank < 4) : ByRatio (matrix u) 3 := by
  obtain ⟨c,shift,law,sol⟩ := relation (fun r i => u r (s i))
    (show ((matrix u).submatrix id s).rank < Fintype.card (Fin 4) by simpa)
  rcases four (I := Fin 4) (by decide) c with room | ⟨a,b,i,j,h⟩
  · exact signed_ratios (a := shift) apart law sol room
  let e := Split.order a b i j
  have sep : Distinct (matrix u) (s ∘ e) := fun x y ne =>
    apart _ _ (h.bijective.injective.ne ne)
  exact of_tests (a := shift ∘ e) sep (h.three law (w := observe u s shift) sol)

omit [Fintype I] in
theorem three_ratios (rank : (matrix u).rank = 3)
    (extra : ∃ f : Fin 4 → J, Distinct (matrix u) f) :
    ByRatio (matrix u) 3 := by
  obtain ⟨s,sep⟩ := extra
  exact three_selected sep ((rank_submatrix_le _ _ _).trans_lt (by omega))

end Mettapedia.Combinatorics.WitnessRigidity.Laurent
