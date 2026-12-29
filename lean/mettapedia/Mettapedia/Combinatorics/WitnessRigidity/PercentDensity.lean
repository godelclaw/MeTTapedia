import Mettapedia.Combinatorics.WitnessRigidity.PercentClean

/-!
# A density theorem allowing repeated probes on empty edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass RereadGap
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B}
variable {u v : J → I} {r : ℕ} {t : ℝ}

variable [Fintype I] [Fintype J]

theorem clean_mass (h : Sound edge L R E) (he : ∀ j, edge (u j) (v j))
    (hp : Pairs u v) (hm : Distribution m) (ht : 0 ≤ t)
    (hr : ∀ j, Reversible m (u j) (v j) t) (p : Bits I → A) (s : Bits I → B) :
    ∑ y ∈ univ.filter (Clean L R E p s u v), m y ≤ t ^ Fintype.card J := by
  let S := (univ.filter (Clean L R E p s u v)).filter fun y => m y ≠ 0
  have heq : ∑ y ∈ univ.filter (Clean L R E p s u v), m y = ∑ y ∈ S, m y := by
    simp only [S,sum_filter]
    exact sum_congr rfl fun y _ => by by_cases hh : m y = 0 <;> simp [hh]
  have ha (y) (hy : y ∈ S) := orient hp hr (mem_filter.mp hy).2 univ
  choose! f hf ho using ha
  have hi : Set.InjOn f S := by
    intro y hy z hz h'
    have hh := ho z hz
    rw [← h'] at hh
    exact Clean.unique h he (mem_filter.mp (mem_filter.mp hy).1).2
      (mem_filter.mp (mem_filter.mp hz).1).2 (ho y hy) hh
  rw [heq]
  refine le_trans ?_ (quiet_all hp hm hr ht)
  have hu : S.image f ⊆ univ.filter (fun y : Bits I => ∀ j, y (u j) = false) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,fun j => ((ho z hz).1 j (mem_univ _)).1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => hm.pos i))
  rw [sum_image hi]
  exact sum_le_sum fun y hy => (hf y hy).symm.le

variable [Fintype A] [Fintype B]

theorem partner_bound (h : Slice edge L R E p s w)
    (hm : Distribution m) (hw : ∀ z, w z ≤ m z)
    (hp : Determines L p w) (hs : Determines R s w) (hx : w x ≠ 0)
    (ht : 0 ≤ t) (hl : t ≤ 1) (he : ∀ j, ExtendsZero m (u j) (v j) t)
    (ha : Matching edge L R (p x) (s x) u v) (hg : Guard L R E u v r)
    (h₀ : ∀ j, x (u j) = false ∧ x (v j) = false) :
    (1-t)^(2*r) * (∑ y, if Partners E p s w x y then w y else 0) ≤
      ∑ z ∈ univ.filter (Clean L R E p s u v), m z := by
  let S := univ.filter (Partners E p s w x)
  let T := univ.filter (Clean L R E p s u v)
  let f y := (p y,s y)
  rw [← sum_filter]
  change (1-t)^(2*r) * (∑ y ∈ S, w y) ≤ ∑ z ∈ T, m z
  rw [← sum_fiberwise S f,← sum_fiberwise T f,mul_sum]
  apply sum_le_sum
  intro i _
  rcases (S.filter fun y => f y = i).eq_empty_or_nonempty with h₁|⟨y,hy0⟩
  · rw [h₁,sum_empty,mul_zero]
    exact sum_nonneg fun z _ => hm.pos z
  obtain ⟨hy1,rfl⟩ := mem_filter.mp hy0
  have hy : w y ≠ 0 := ((mem_filter.mp hy1).2).1
  have hc : Cross E p s x y := ((mem_filter.mp hy1).2).2
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr hl) _))
    (cleaning hm ht hl he ha hg (h.follow x hx) h₀ (h.follow y hy) hc (hp _ hy) (hs _ hy))
  rw [sum_filter,sum_filter]
  apply sum_le_sum
  intro z _
  have hn : 0 ≤ if Agrees y z (L.reads (p y) ∪ R.reads (s y)) then m z else 0 :=
    by split; exact hm.pos _; exact le_rfl
  split
  · next hz =>
    split
    · next hu =>
      have hh := h.follow z hz.1
      simp only [f,Prod.mk.injEq] at hu
      rw [Paired,hu.1,hu.2] at hh
      have ha' : Agrees y z (L.reads (p y) ∪ R.reads (s y)) := by
        intro j hj
        rcases mem_union.mp hj with hj|hj
        · exact (h.follow y hy).1.agrees hh.1 j hj
        · exact (h.follow y hy).2.agrees hh.2 j hj
      rw [ite_eq_left ha']
      exact hw z
    · exact hn
  · exact hn

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
