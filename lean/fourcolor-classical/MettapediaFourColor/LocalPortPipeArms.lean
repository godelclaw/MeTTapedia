import MettapediaFourColor.LocalPortPipeAtom

/-!
# The two arms split together

Summing the forks reduces the boundary to one equation on each
cycle. Only the four arms remain after cancellation.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {f g h : Field n} {a b : Ink}

theorem Legal.arm_sum (hf : Legal f) : f.pent 0 + f.pent 4 = f.turn 0 + f.turn 10 := by
  have p : f.pent 0 + f.pent 4 = ∑ i, f.link i := by
    simp_rw [fun i => (hf.inner i).eq]
    rw [Fin.sum_univ_four]
    change _ = (f.pent 0 + f.pent 1) + (f.pent 1 + f.pent 2) +
      (f.pent 2 + f.pent 3) + (f.pent 3 + f.pent 4)
    have c (x y : Ink) : x + (x + y) = y := by rw [← add_assoc,ink_twice,zero_add]
    simp only [add_assoc, c]
  rw [p,← add_zero (∑ i, f.link i),← hf.parity 0]
  simp_rw [fun i => (hf.front i).eq,fun i => (hf.outer i).eq]
  rw [Fin.sum_univ_four]
  simp only [Column,Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  let t (i) := f.turn i
  change (t 1 + t 2) + (t 3 + t 4) + (t 5 + t 6) + (t 7 + t 8) +
    ((t 0 + t 1) + ((t 2 + t 3) + ((t 4 + t 5) +
      ((t 6 + t 7) + ((t 8 + t 9) + (t 9 + t 10)))))) = _
  calc
    _ = t 0 + t 10 + ((t 1 + t 1) + (t 2 + t 2) + (t 3 + t 3) +
          (t 4 + t 4) + (t 5 + t 5) + (t 6 + t 6) + (t 7 + t 7) +
          (t 8 + t 8) + (t 9 + t 9)) := by ac_rfl
    _ = _ := by simp only [ink_twice,add_zero]; rfl

theorem Legal.exit (hf : Legal f) (p : f.pent 0 ≠ f.pent 4) : Exit f :=
  ⟨p,fun e => p ((ink_zero _ _).mp (hf.arm_sum.trans ((ink_zero _ _).mpr e)))⟩

theorem atom_direct (hf : Legal f) (hg : Legal g) (s : Solid f a)
    (nz : b ≠ 0) (t : Pair b f g) (c : cost f g = 4 * (n + 1) + 3)
    (d : f.pent 0 ≠ g.pent 0) (u : f.pent 4 = g.pent 4) : Atom b f g := by
  refine ⟨nz,hf,hg,t,.inl 0,d,?_⟩
  intro h hh r m
  have w : h.pent 4 = f.pent 4 :=
    (r (.inl 4)).elim id (fun e => e.trans u.symm)
  apply r.all
  rw [c]
  apply direct hf hh s
  apply hh.exit
  rw [w,← hf.closed (hf.links s)]
  exact Ne.symm m

theorem atom_cross (hf : Legal f) (hg : Legal g) (s : Solid f a)
    (nz : b ≠ 0) (t : Pair b f g) (c : cost f g = 4 * (n + 1))
    (d : f.wire 0 4 ≠ g.wire 0 4) : Atom b f g := by
  refine ⟨nz,hf,hg,t,.inr (.inr (.inr (.inl (0,4)))),d,?_⟩
  intro h hh r m
  apply r.all
  rw [c]
  exact crossing hf hh s (fun v => m ((s 0 4).trans (v 0 4).symm))

end
end FourColor.Augment.Local.Port.Pipe
