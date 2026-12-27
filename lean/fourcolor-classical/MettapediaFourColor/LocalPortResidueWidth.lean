import MettapediaFourColor.LocalPortResidueSeven
import MettapediaFourColor.LocalPortResidueSweep

/-!
# A linear test for the last six groups

A group can contain any number of indices. Test that vanishing
propagates in each group and that each group can be made nonzero
individually after all forced equalities. There is no assumption
that the witnesses realizing the different groups agree.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type*} {W U : Submodule K (I → K)} {F T : Finset I}
  {i j k : I} {a b : K}

def Width (W : Submodule K (I → K)) (F : Finset I) (n : ℕ) :=
  ∀ T ⊆ F, Separate W T → T.card ≤ n

def Groups (W : Submodule K (I → K)) (F B : Finset I) :=
  ∀ i ∈ F, ∃ j ∈ B, ∀ x ∈ W, x i = 0 ↔ x j = 0

theorem Groups.width {B : Finset I} (g : Groups W F B) : Width W F B.card := by
  intro T sub sep
  classical
  by_cases e : T.Nonempty
  · obtain ⟨i₀,_⟩ := e
    let m (i : I) := if h : i ∈ F then (g i h).choose else i₀
    have read (i) (p : i ∈ T) : m i ∈ B ∧ ∀ x ∈ W, x i = 0 ↔ x (m i) = 0 := by
      unfold m
      rw [dite_eq_left (sub p)]
      exact (g i (sub p)).choose_spec
    refine Finset.card_le_card_of_injOn m (fun i p => (read i p).1) ?_
    intro l hl k hk same
    by_contra ne
    obtain ⟨x,p,z,u⟩ := sep l hl k hk ne
    exact u (((read k hk).2 x p).mpr (same ▸ ((read l hl).2 x p).mp z))
  simp [Finset.not_nonempty_iff_eq_empty.mp e]

theorem Groups.live {B : Finset I} (g : Groups W F B) (l : Live W B) : Live W F := by
  intro i hi
  obtain ⟨j,hj,h⟩ := g i hi
  obtain ⟨x,p,n⟩ := l j hj
  exact ⟨x,p,fun e => n ((h x p).mp e)⟩

theorem six [Finite I] (s : Stable W F) (sub : T ⊆ F) (small : Width W T 6) :
    Works W T ↔ Live W T := by
  constructor
  · rintro ⟨x,p,h⟩ i hi
    exact ⟨x,p,h i hi⟩
  intro l
  by_contra h
  obtain ⟨S,u,b⟩ := extract h
  have large := b.seven (b.cap (u.trans sub) s) (fun i hi => l i (u hi))
  have few := small S u b.separate
  omega

theorem six_after [Finite I] (t : Tighten F W U) (s : Stable U F)
    (r : Schedule U F T) (small : Width U T 6) :
    Works W F ↔ Live U T := by
  rw [← t.works,← six s r.sub small]
  constructor
  · rintro ⟨x,p,h⟩
    exact ⟨x,p,fun i hi => h i (r.sub hi)⟩
  rintro ⟨x,p,h⟩
  obtain ⟨z,u,hz,_⟩ := r.lift p h
  exact ⟨z,u,hz⟩

theorem obstruction [Finite I] (t : Tighten F W U) (s : Stable U F)
    (r : Schedule U F T) (h : ¬ Works W F) (l : Live U T) :
    ∃ B ⊆ T, 7 ≤ B.card ∧ Block U B ∧ Cap U B ∧ ¬ PairMove U B := by
  have bad : ¬ Works U T := by
    rintro ⟨x,p,hx⟩
    obtain ⟨z,u,hz,_⟩ := r.lift p hx
    exact h (t.works.mp ⟨z,u,hz⟩)
  obtain ⟨B,m,b⟩ := extract bad
  have cap := b.cap (m.trans r.sub) s
  exact ⟨B,m,b.seven cap (fun i hi => l i (m hi)),b,cap,b.no_pair⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
