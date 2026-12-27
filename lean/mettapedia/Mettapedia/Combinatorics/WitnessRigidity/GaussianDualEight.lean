import Mettapedia.Combinatorics.WitnessRigidity.GaussianDualProduct

/-!
# Eight projective rows suffice to exhaust a circuit with distinct coefficient classes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianDual
open AddMonoidAlgebra Complex GaussianTerm GaussianStar GaussianRay Finset
open scoped Classical

variable {F G : Frame} {y z v : Row} {i j k : Idx} {S : Finset Row} {u : Term}

theorem cycle_neg {a b c : Term} (p : b = a*c) (q : c = b*a) (n : a ≠ 1) :
    a = -1 := by
  have sq : a*a = 1 := by
    suffices (a*a)*b = 1*b from mul_right_cancel this
    rw [one_mul,mul_assoc,mul_comm a b,← q,← p]
  have h : a.pol^2 = 1 := by rw [pow_two,← Term.pol_mul,sq,Term.pol_one]
  have e := (sq_eq_one_iff.mp h).resolve_left (fun r => n (Term.injective
    (by simpa using r)))
  exact Term.injective (by simpa using e)

theorem no_cycle {a b c : Term} (p : b = a*c) (q : c = b*a) (r : a = c*b)
    (an : a ≠ 1) (bn : b ≠ 1) (cn : c ≠ 1) : False := by
  have u := cycle_neg p q an
  have v := cycle_neg q r bn
  have w := cycle_neg r p cn
  have z := congrArg Term.phase p
  norm_num [u,v,w] at z

theorem impossible (f : Full F S) : False := by
  obtain ⟨G,v,m⟩ := pairing f
  choose σ y p s t using m.joint
  have inj : Function.Injective σ := by
    intro i j e
    exact m.unique (p i) (p j) (s i) (s j) (t i) (e.symm ▸ t j)
  have no (i) := m.different (s i) (t i)
  let k : Idx := 0
  let i := σ k
  obtain ⟨j,h⟩ := third (no k)
  have b := h.next.next.swap
  change Tri i j k at b
  have a : σ i = j := by
    rcases b.all (σ i) with e | e | e
    · exact (no i e).elim
    · exact e
    have r : σ j = i ∨ σ j = k := (b.all (σ j)).imp_right (fun v => v.resolve_left (no j))
    exact r.elim (fun w => (b.2.1 (inj w)).elim) (fun w => (b.1 (inj (e.trans w.symm))).elim)
  have d : σ j = k := by
    rcases b.all (σ j) with e | e | e
    · exact (b.2.1 (inj e)).elim
    · exact (no j e).elim
    exact e
  have l := m.product b (p k) (s k) (t k)
  have x := m.product b.next (p i) (s i) (a ▸ t i)
  have z := m.product b.next.next (p j) (s j) (d ▸ t j)
  exact no_cycle l x z (m.ne_one _) (m.ne_one _) (m.ne_one _)

theorem eight (a : ∀ y ∈ S, F.Solves y) (d : ∀ k, F.A k ≠ F.C) :
    S.card ≤ 8 := by
  by_contra! h
  exact impossible (S := S) ⟨a,d,h⟩

end Mettapedia.Combinatorics.WitnessRigidity.GaussianDual
