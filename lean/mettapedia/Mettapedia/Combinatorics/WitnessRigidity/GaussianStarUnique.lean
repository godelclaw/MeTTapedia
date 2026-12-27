import Mettapedia.Combinatorics.WitnessRigidity.GaussianStarLow

/-!
# At most one missed point per minimum pair and two on a nondegenerate plane
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx}

theorem Gap.left_unique (g : Gap y k) (b : Gap z k) (h : Tri i j k)
    (a : F.Solves y) (c : F.Solves z) (e : y i = z i) : y = z := by
  have f := g.eq h a
  rw [e,← b.eq h c] at f
  exact g.unique b h a c (Term.injective (mul_left_cancel₀ (F.side k).nz (add_left_cancel f)))

theorem Gap.only (g : Gap y k) (b : Gap z k) (a : F.Solves y) (c : F.Solves z) : y = z := by
  obtain ⟨i,j,h⟩ := sides k
  by_cases same : (F.A i).coeff 0 = (F.A j).coeff 0
  · obtain ⟨p,q⟩ := g.high h a (g.strict h a same)
    obtain ⟨r,s⟩ := b.high h c (b.strict h c same)
    exact g.unique b h a c (Term.ext (add_left_cancel (p.trans r.symm))
      (mul_left_cancel₀ (F.side k).top (add_left_cancel (q.trans s.symm))))
  have e := (g.pair h).2.1.eq_or_lt.resolve_right (fun l => same (g.tie h a l))
  have f := (b.pair h).2.1.eq_or_lt.resolve_right (fun l => same (b.tie h c l))
  refine g.left_unique b h a c (Term.ext (e.trans f.symm) ?_)
  have p := g.sign h a e
  have q := b.sign h c f
  rcases g.phase h e with u | u <;> rcases b.phase h f with v | v <;>
    first | exact u.trans v.symm | (simp [u,v] at p q; linarith)

theorem Hits.sum (e : Hits y k) (h : Tri i j k) (a : F.Solves y) :
    F.A i * (y i).pol + F.A j * (y j).pol = F.A k - F.C := by
  have f := a.sum h
  unfold Hits at e
  rw [e,Term.pol_neg,Term.pol_one] at f
  linear_combination f

theorem Hits.ext (e : Hits y k) (f : Hits z k) (h : Tri i j k)
    (a : F.Solves y) (c : F.Solves z) (p : y i = z i) : y = z := by
  have r := (e.sum h a).trans (f.sum h c).symm
  rw [p] at r
  exact h.ext p (Term.injective (mul_left_cancel₀ (F.side j).nz (add_left_cancel r)))
    (Eq.trans e (Eq.symm f))

theorem Hits.two_points {w : Row} (e : Hits y k) (f : Hits z k) (g : Hits w k)
    (a : F.Solves y) (c : F.Solves z) (d : F.Solves w)
    (ne : y ≠ z) (proper : F.A k ≠ F.C) : w = y ∨ w = z := by
  obtain ⟨i,j,h⟩ := sides k
  have l := two (F.side i).nz (sub_ne_zero.mpr proper) (e.sum h a) (f.sum h c)
    (g.sum h d) (fun u => ne (e.ext f h a c u))
  exact l.imp (g.ext e h d a) (g.ext f h d c)

end Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
