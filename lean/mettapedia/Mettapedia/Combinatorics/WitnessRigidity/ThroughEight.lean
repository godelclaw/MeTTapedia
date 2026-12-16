import Mettapedia.Combinatorics.WitnessRigidity.SpinClique

/-!
# A finite reduction for small ternary quadratics

At density at most three eighths, the large cases reduce to signed
cliques and products of linear forms. This induction requires two
checks in at most eight active signs. The minimum has at most four
active signs, and the two shapes suffice at seven and eight.
The ambient type is fixed throughout. Isolated vertices cost nothing.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j k : ι} {x : Finset ι}
variable {f g : Finset ι → F} {A B : ι → ι → F} {e : F} {S T : Finset ι}

structure Classification (f : Finset ι → F) (A : ι → ι → F) : Prop where
  minimum : MinimumBound f A
  shape : 7 ≤ (vertices A).card → Factored f A ∨ Clique A (vertices A)

/-- A finite family of obligations up to relabeling and isolated signs. -/
def ThroughEight (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  ∀ (f : Finset ι → F) (A : ι → ι → F), Quadratic f A → 0 < weight f → Light f →
    (vertices A).card ≤ 8 → Classification f A

theorem Classification.interval (h : Classification f A) (q : Quadratic f A)
    (lf : Light f) (big : 7 ≤ (vertices A).card) :
    2^Fintype.card ι < 4 * weight f ∧ 8 * weight f < 3 * 2^Fintype.card ι := by
  rcases h.shape big with z|c
  · exact z.interval q big
  · exact q.clique_interval c big lf

theorem Classification.patch (h : Classification f A) (q : Quadratic f A)
    (big : 7 ≤ S.card) (sub : S ⊆ vertices A) (sup : vertices A ⊆ insert k S) :
    Patch A S := by
  rcases h.shape (big.trans (card_le_card sub)) with z|c
  · obtain ⟨i,j,s⟩ := z.star q
    exact s.patch big sub sup
  exact (c.subset sub).patch big

theorem merge_subset (A : ι → ι → F) (i j : ι) (e : F) :
    vertices (merge A i j e) ⊆ insert j (outside A i j) := by
  intro k hk
  by_cases kj : k = j
  · simp [kj]
  obtain ⟨l,h⟩ := mem_vertices.mp hk
  have ki : k ≠ i := fun hi => h (by simp [merge,hi])
  apply mem_insert_of_mem
  refine mem_outside.mpr ⟨?_,ki,kj⟩
  by_contra hn
  have hz : ∀ l, A k l = 0 := by simpa [mem_vertices] using hn
  exact h (by simp [merge,hz,kj])

theorem Quadratic.classify (q : Quadratic f A) (pos : 0 < weight f) (lf : Light f)
    (base : ThroughEight ι) : Classification f A := by
  induction n : (vertices A).card using Nat.strong_induction_on generalizing f A with
  | h n ih =>
    by_cases small : (vertices A).card ≤ 8
    · exact base f A q pos lf small
    have big : 9 ≤ (vertices A).card := by omega
    have large : 7 ≤ (vertices A).card := by omega
    have shape : Factored f A ∨ Clique A (vertices A) := by
      by_cases fac : Factored f A
      · exact Or.inl fac
      right
      suffices p : Covered A (vertices A) from p.clique big q.symm
      intro i hi j hj ne
      obtain ⟨e,he,le⟩ := q.lighter i j
      have reduced := q.contracted ne e
      have hz : 0 < weight (contract f A i j e) := Nat.pos_of_ne_zero
        (fun z => fac ⟨i,hi,j,hj,ne,e,he,z⟩)
      have light : Light (contract f A i j e) :=
        le_trans (Nat.mul_le_mul_left 8 le) lf
      have h := ih _ ((merge_smaller hi hj e).trans_eq n) reduced hz light rfl
      have sub := q.retains ne he big lf h.minimum
      have size : 7 ≤ (outside A i j).card := by have := outside_size A i j; omega
      apply (h.patch reduced size sub (merge_subset A i j e)).congr
      intro a ha b hb
      obtain ⟨_,ai,aj⟩ := mem_outside.mp ha
      obtain ⟨_,bi,bj⟩ := mem_outside.mp hb
      exact merge_rest ai aj bi bj q.diag
    have low : 2^Fintype.card ι < 4 * weight f := by
      rcases shape with fac|c
      · exact (fac.interval q large).1
      · exact (q.clique_interval c large lf).1
    exact ⟨⟨low.le,fun h => (low.ne h.symm).elim⟩,fun _ => shape⟩

/-- At the endpoint the interaction has at most six active signs. -/
theorem Quadratic.endpoint (q : Quadratic f A)
    (eq : 8 * weight f = 3 * 2^Fintype.card ι) (base : ThroughEight ι) :
    (vertices A).card ≤ 6 := by
  have pos : 0 < weight f := by have := Nat.two_pow_pos (Fintype.card ι); omega
  by_contra! h
  exact (q.classify pos eq.le base).interval q eq.le h |>.2.ne eq

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
