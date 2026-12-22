import Mettapedia.Combinatorics.WitnessRigidity.OrbitGroup

/-!
# Counting by differences inside a finite subgroup

The same translate argument bounds the number of collisions and
bounds below the order of the intersection of two kernels.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Orbit
open Finset
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
theorem by_difference {S : Finset X} {R : Finset (X × X)} {K : X → Finset X}
    (inside : ∀ p ∈ R, p.1-p.2 ∈ S)
    (move : ∀ p ∈ R, ∀ q ∈ R, p.1-p.2 = q.1-q.2 → p.2-q.2 ∈ K (p.1-p.2)) :
    #R ≤ ∑ d ∈ S, #(K d) := by
  classical
  let δ (p : X × X) := p.1-p.2
  have t := sum_card_fiberwise_eq_card_filter R S δ
  rw [filter_true_of_mem inside] at t
  rw [← t]
  apply sum_le_sum
  intro d _
  let U := R.filter (fun p => δ p = d)
  by_cases a : U.Nonempty
  · obtain ⟨q,hq⟩ := a
    obtain ⟨m,e⟩ := mem_filter.mp hq
    refine card_le_card_of_injOn (fun p => p.2-q.2) ?_ ?_
    · intro p hp
      obtain ⟨n,k⟩ := mem_filter.mp hp
      change p.2-q.2 ∈ K d
      rw [← k]
      exact move p n q m (k.trans e.symm)
    · rintro ⟨u,v⟩ h ⟨w,z⟩ l b
      have g : v = z := sub_left_inj.mp b
      have f : u-v = w-z := (mem_filter.mp h).2.trans (mem_filter.mp l).2.symm
      rw [g] at f
      exact Prod.ext (sub_left_inj.mp f) g
  · rw [show R.filter (fun p => δ p = d) = ∅ from not_nonempty_iff_eq_empty.mp a,card_empty]
    exact Nat.zero_le _

variable {S : Finset X} {f : X → Y} {H : X → X → Y}

omit [DecidableEq X] in
theorem Regular.meet (h : Regular f H) (s : GroupSet S) (x y : X) :
    #(ker H S x) * #(ker H S y) ≤ #S * #(ker H (ker H S x) y) := by
  rw [← card_product,← smul_eq_mul,← sum_const]
  apply by_difference
  · intro p a
    obtain ⟨u,v⟩ := mem_product.mp a
    exact s.sub (mem_filter.mp u).1 (mem_filter.mp v).1
  intro p a q b e
  obtain ⟨i,j⟩ := mem_product.mp a
  obtain ⟨l,r⟩ := mem_product.mp b
  have eq : p.2-q.2 = p.1-q.1 := by linear_combination (norm := abel) -e
  exact mem_filter.mpr ⟨eq.symm ▸ (h.space s x).sub i l,
    (mem_filter.mp ((h.space s y).sub j r)).2⟩

omit [DecidableEq X] in
theorem Regular.pairs (h : Regular f H) (s : GroupSet S) :
    #((S ×ˢ S).filter fun p => f p.1 = f p.2) ≤ mass H S := by
  apply by_difference
  · intro p a
    obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp a).1
    exact s.sub i j
  intro p a q b e
  obtain ⟨i,m⟩ := mem_filter.mp a
  obtain ⟨j,l⟩ := mem_filter.mp b
  exact mem_filter.mpr ⟨s.sub (mem_product.mp i).2 (mem_product.mp j).2,
    h.cancel (by simpa) (by rwa [e,sub_add_cancel])⟩

end Mettapedia.Combinatorics.WitnessRigidity.Orbit
