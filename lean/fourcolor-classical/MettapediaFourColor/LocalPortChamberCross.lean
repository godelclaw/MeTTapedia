import MettapediaFourColor.LocalPortChamberProfile

/-!
# Crossing eliminates the free parameter

On the rim A B A B C D the A-C path from 0 to 4 and the B-D
path from 3 to 5 cannot both exist. In the first separation
switch at 0 and fill with D,A. In the second switch at 3 and
fill with C,B. Whether the repeated corner also switches is
irrelevant to the reconstruction.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Six (signature PairAt cuts cuts_valid fixed_pair)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}

abbrev Pattern (w : Word 6) :=
  w 2 = w 0 ∧ w 3 = w 1 ∧ w 0 ≠ w 1 ∧ w 0 ≠ w 4 ∧ w 0 ≠ w 5 ∧
  w 1 ≠ w 4 ∧ w 1 ≠ w 5 ∧ w 4 ≠ w 5

private theorem pattern (ok : Proper w) (all : ¬ Fill w)
    (sig : signature w = signatures 0) : Pattern w := by
  refine reduce (fun v => signature v = signatures 0 → Pattern v) ?_ ?_ ok all sig
  · intro x y v ih h
    have e : signature (fix x y ∘ v) = signatures 0 := by
      by_contra bad
      have l := fixed_entry (w := v) x y 0
      simp [entry,h,bad] at l
    simpa only [Pattern,Function.comp_apply,ne_eq,(fix_inj x y).eq_iff] using ih e
  · decide +kernel

private def cross : Probe 6 :=
  ⟨![true,false,true,false,true,false],0,3,4,5,3⟩

private theorem layer_read :
    ∀ A B C D : Ink, A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
    A + C = B + D ∧ layer (A+C) ![A,B,A,B,C,D] = cross.mask := by
  decide +kernel

private theorem away {a : Ink} {i j : W} (ne : p j ≠ p i) (other : p j ≠ p i + a) :
    Vertex.flip H p a i j = p j := by
  apply ite_eq_right
  intro walk
  exact (Vertex.two_colours walk).elim ne other

theorem escape (disk : Divides H z) (m : Pattern (p ∘ z)) :
    ∃ q, Vertex.Step H p q ∧ Fill (q ∘ z) := by
  obtain ⟨e2,e3,ab,ac,ad,bc,bd,cd⟩ := m
  simp only [Function.comp_apply] at *
  let a := p (z 0) + p (z 4)
  have nz : a ≠ 0 := fun h => ac ((ink_zero _ _).mp h)
  have eq : ![p (z 0),p (z 1),p (z 0),p (z 1),p (z 4),p (z 5)] = p ∘ z := by
    funext j
    fin_cases j <;> first | rfl | exact e2.symm | exact e3.symm
  obtain ⟨e,lay⟩ := layer_read _ _ _ _ ab ac ad bc bd cd
  rw [eq] at lay
  have ea : p (z 0) + a = p (z 4) := by simp [a,← add_assoc]
  have eb : p (z 3) + a = p (z 5) := by rw [e3]; simp [a,e,← add_assoc]
  by_cases path : (Vertex.chains H p a).Reachable (z 0) (z 4)
  · have cut : ¬ (Vertex.chains H p a).Reachable (z 3) (z 5) :=
      separated disk (show cross.Valid by decide +kernel) lay path
    refine ⟨_,⟨a,nz,z 3,rfl⟩,p (z 4),p (z 1),?_⟩
    simp only [Function.comp_apply,
      away (p := p) (H := H) (i := z 3) (a := a) (j := z 0)
      (by rwa [e3]) (by rwa [eb]),
      away (p := p) (H := H) (i := z 3) (a := a) (j := z 2)
      (by rwa [e2,e3]) (by rwa [eb,e2]),
      away (p := p) (H := H) (i := z 3) (a := a) (j := z 4)
      (by rw [e3]; exact bc.symm) (by rwa [eb])]
    simp only [Vertex.flip,ite_eq_left Reachable.rfl,ite_eq_right cut,eb,e2]
    have eb' : p (z 1) + a = p (z 5) := by rwa [← e3]
    split <;> grind
  · refine ⟨_,⟨a,nz,z 0,rfl⟩,p (z 5),p (z 0),?_⟩
    simp only [Function.comp_apply,
      away (p := p) (H := H) (i := z 0) (a := a) (j := z 1)
      ab.symm (by rwa [ea]),
      away (p := p) (H := H) (i := z 0) (a := a) (j := z 3)
      (by rw [e3]; exact ab.symm) (by rwa [ea,e3]),
      away (p := p) (H := H) (i := z 0) (a := a) (j := z 5)
      ad.symm (by rw [ea]; exact cd.symm)]
    simp only [Vertex.flip,ite_eq_left Reachable.rfl,ite_eq_right path,ea,e2,e3]
    split <;> grind

theorem rigid (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, ¬ Fill (p ∘ z)) :
    ∃ t : ℤ, (S.card : ℤ) = 18*t ∧ frequency S z = counts 0 t := by
  have h : frequency S z 0 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ite_eq_right fun e => ?_
    obtain ⟨q,s,f⟩ := escape disk (pattern (rim p hp) (all p hp) e)
    exact all q (cl.step _ hp _ s) f
  obtain ⟨r,t,_,_,n,c⟩ := distribution disk cl rim all
  rw [c] at h
  change r = 0 at h
  subst r
  exact ⟨t,by simpa using n,c⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber
