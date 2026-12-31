import MettapediaFourColor.LocalPortPrismSwitch

/-!
# Five marked edges suffice

Suppose no exit is possible in three rounds. Through round two the
last three marks must show all three differences. Otherwise break
the crossed equalities in one round. Thus we can sort the last
triple independently. Put the first requested colour at e, then the
second at f. At most two transpositions are needed.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}

omit [NeZero n] in
theorem locate {v : Fin n → Ink} (nz : ∀ i, v i ≠ 0)
    (all : Rainbow v d e f) (i) : v i = v d ∨ v i = v e ∨ v i = v f :=
  (show ∀ x y u w : Ink, x ≠ 0 → y ≠ 0 → u ≠ 0 → w ≠ 0 → Three y u w →
    x = y ∨ x = u ∨ x = w by decide +kernel) _ _ _ _ (nz i) (nz d) (nz e) (nz f) all

variable [Finite W]

theorem exit_three (disk : PlanarCuts H z) (rim : Rim H z) (ok : Vertex.Proper H p)
    (fr : Frame b c d e f) : ∃ q, Rounds H 3 p q ∧ Out (gap z q) b c d e f := by
  by_contra! no
  have full (q) (path : Rounds H 2 p q) : Rainbow (gap z q) d e f := by
    by_contra two
    obtain ⟨r,last,out⟩ := break_cross disk rim (Vertex.route_proper ok path.route) fr two
    exact no _ (path.trans last) out
  have miss (q) (path : Rounds H 2 p q) :
      gap z q b ≠ gap z q c ∧ ¬ Same (gap z q) b c e f := by
    have h := no q (path.mono (by decide))
    rw [Out,ite_eq_left (full _ path)] at h
    exact not_or.mp h
  have align : ∃ q, Rounds H 1 p q ∧ gap z q b = gap z q e := by
    have rich := full p .stay
    rcases locate (nonzero rim ok) rich b with h|h|h
    · obtain ⟨q,path,u⟩ := switch disk rim ok rich.1
      have g := u.resolve_left (full _ (path.mono (by decide))).1
      exact ⟨q,path,by simp [g,Equiv.swap_apply_of_ne_of_ne fr.bd fr.be,h]⟩
    · exact ⟨p,.stay,h⟩
    obtain ⟨q,path,u⟩ := switch disk rim ok rich.2.2
    have g := u.resolve_left (full _ (path.mono (by decide))).2.2
    exact ⟨q,path,by simp [g,Equiv.swap_apply_of_ne_of_ne fr.be fr.bf,h]⟩
  obtain ⟨q,path,h⟩ := align
  have good := Vertex.route_proper ok path.route
  have rich := full _ (path.mono (by decide))
  obtain ⟨diff,left⟩ := miss _ (path.mono (by decide))
  have cd : gap z q c = gap z q d := by
    rcases locate (nonzero rim good) rich c with u|u|u
    · exact u
    · exact (diff (h.trans u.symm)).elim
    exact (left ⟨h,u⟩).elim
  have ed : e ≠ d := fun he => rich.1 (by rw [he])
  have ef : e ≠ f := fun he => rich.2.2 (by rw [he])
  obtain ⟨r,last,v⟩ := switch disk rim good rich.2.1
  have g := v.resolve_left (full _ (path.trans last)).2.1
  refine (miss _ (path.trans last)).2 ?_
  simpa only [Same,g,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne fr.bd fr.bf,
    Equiv.swap_apply_of_ne_of_ne ed ef,Equiv.swap_apply_of_ne_of_ne fr.cd fr.cf,
    Equiv.swap_apply_right] using And.intro h cd

theorem reach (disk : PlanarCuts H z) (rim : Rim H z) (ok : Vertex.Proper H p)
    (fr : Frame b c d e f) :
    ∃ q, Vertex.Route H p q ∧ Vertex.Proper H q ∧ Out (gap z q) b c d e f := by
  obtain ⟨q,path,out⟩ := exit_three disk rim ok fr
  exact ⟨q,path.route,Vertex.route_proper ok path.route,out⟩

end
end FourColor.Augment.Local.Port.Dual.Prism
