import Mettapedia.Combinatorics.WitnessRigidity.RootPackingParts

/-!
# A packing invariant quantified over all completions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

def Touch (G : System I X) (A : Parts I X) (a : X) :=
  ∃ i, G.ok i (insert a (A i))

structure Completion (G : System I X) (t : I → ℕ) (K P : Parts I X)
    : Prop extends Pack G t P where
  incl : ∀ i, K i ⊆ P i

/-- K records a feasible initial segment in each part. Every segment
except the designated one has one point outside its active subset A. -/
structure Frame (G : System I X) (t : I → ℕ) (r : I)
    (A K : Parts I X) : Prop where
  active : ∀ i, A i = ∅ ∨ G.ok i (A i)
  part : ∀ i, G.ok i (K i)
  sub : ∀ i, A i ⊆ K i
  full : K r = A r
  size : (K r).card = t r
  gap : ∀ i, i ≠ r → (K i).card = (A i).card + 1
  extend : ∃ P, Completion G t K P
  stable : ∀ ⦃P a⦄, Completion G t K P → Free P a → Touch G A a → False

variable {G : System I X} {P A K : Parts I X} {i j r : I} {S T : Finset X} {a b : X}
    {t : I → ℕ}

theorem System.persist (h : G.ok i (insert a S)) (ht : G.ok i T) (he : S ⊆ T) :
    G.ok i (insert a T) := by
  by_cases ha : a ∈ T
  · rwa [insert_eq_of_mem ha]
  obtain ⟨x,hx,hn,h₁⟩ := G.step ht h (fun hh => ha (hh (mem_insert_self _ _)))
  have hh := (mem_insert.mp hx).resolve_right (fun hs => hn (he hs))
  exact hh ▸ h₁

theorem Completion.replace (p : Completion G t K P) (ha : Free P a)
    (hs : G.ok i S) (he : S ⊆ insert a (P i)) (hc : S.card = t i) (hk : K i ⊆ S) :
    Completion G t K (Function.update P i S) := by
  refine ⟨p.toPack.exchange ha hs he hc,fun j => ?_⟩
  by_cases h : j = i
  · simpa [h] using hk
  · simpa [Function.update_of_ne h] using p.incl j

theorem Completion.restrict (p : Completion G t (Function.update K i S) P)
    (hk : K i ⊆ S) : Completion G t K P := by
  refine ⟨p.toPack,fun j => ?_⟩
  by_cases h : j = i
  · subst j
    exact hk.trans (by simpa using p.incl i)
  · simpa [Function.update_of_ne h] using p.incl j

theorem Pack.start (p : Pack G t P)
    (hn : ¬∃ Q, Pack G (Increases t r) Q) : ∃ A K, Frame G t r A K := by
  refine ⟨Function.update (fun _ => ∅) r (P r),
    Function.update (fun i => {G.root i}) r (P r), ?_,?_,?_,by simp,by simp [p.size],?_,?_,?_⟩
  · intro j
    by_cases hj : j = r
    · exact .inr (by simpa [hj] using p.ok r)
    · exact .inl (by simp [hj])
  · intro j
    by_cases hj : j = r
    · simpa [hj] using p.ok r
    · simpa [Function.update_of_ne hj] using G.seed j
  · intro j
    by_cases hj : j = r <;> simp [hj]
  · intro j hj
    simp [hj]
  · refine ⟨P,p,fun j => ?_⟩
    by_cases hj : j = r
    · simp [hj]
    · simp [hj,G.fixed (p.ok j)]
  · rintro Q a q ha ⟨i,hy⟩
    by_cases hi : i = r
    · subst i
      rw [Function.update_self] at hy
      have hh : P r ⊆ Q r := by simpa using q.incl r
      exact hn ⟨_,q.toPack.grow ha (G.persist hy (q.ok r) hh)⟩
    · simp [hi] at hy
      exact ha i ((mem_singleton.mp (G.fixed hy)) ▸ G.fixed (q.ok i))

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
