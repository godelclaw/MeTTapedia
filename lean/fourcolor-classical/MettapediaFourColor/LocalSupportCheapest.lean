import MettapediaFourColor.LocalSupportHistogram

/-!
# Choosing all overlap minima simultaneously
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

attribute [local instance] Classical.propDecidable
open Region.Cut
variable {V : Type} {G F H M : SimpleGraph V} {S : V → Prop} {i j : V}

variable [Fintype V] {w z : Sym2 V → Ink}

/-- Keep the very same complete colouring z. Only the return systems
are replaced. There is no requirement that intermediate colours already
constitute a solution on the alternating components. -/
def Compatible (G F H : SimpleGraph V) (w z : Sym2 V → Ink) :=
  Delta G F H w ∧ Sound G z ∧ Agrees G (F ⊔ H) (duet F H + w) z

variable [DecidableRel G.Adj]

theorem Compatible.change (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (t : Compatible G F H w z) {a} (p : Shift (F ⊔ H) a) :
    Compatible G F H (w + put (F ⊔ H) a) z := by
  obtain ⟨r,x⟩ := t.1.shift g m n p
  refine ⟨r,t.2.1,?_⟩
  intro i j e no
  rw [t.2.2 e no,Pi.add_apply,Pi.add_apply,x e no]

omit [Fintype V] [DecidableRel G.Adj] in
theorem Compatible.same (t : Compatible G F H w z) {v} (h : Compatible G F H v z) :
    Agrees G (F ⊔ H) w v := by
  intro i j e no
  have eq := (h.2.2 e no).symm.trans (t.2.2 e no)
  simp only [Pi.add_apply,add_right_inj] at eq
  exact eq

/-- At each unmarked component minimize the number of occurrences of 11.
The minimum is the frequency of a least frequent difference on that
component. A single pair of binary systems attains them all. -/
theorem Compatible.optimal (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (t : Compatible G F H w z) :
    ∃ v, Compatible G F H v z ∧
      (∀ i, ¬mark F H i → ∀ c, frequency (F ⊔ H) v i (1, 1) ≤ frequency (F ⊔ H) w i c) ∧
      (∀ u, Compatible G F H u z → ∀ i,
        frequency (F ⊔ H) v i (1, 1) ≤ frequency (F ⊔ H) u i (1, 1)) := by
  choose c _ pick using fun i => Finset.exists_min_image (Finset.univ : Finset Ink)
    (frequency (F ⊔ H) w i) Finset.univ_nonempty
  let a := fun i => if mark F H i then (0 : Ink) else (1, 1) + c (base (F ⊔ H) i)
  have p : Shift (F ⊔ H) a := by
    refine ⟨?_,fun i h => ite_eq_left ((tip_iff m n).mp h)⟩
    intro i j e
    have eq : mark F H i ↔ mark F H j :=
      ⟨same_mark m n e.reachable,same_mark m n e.symm.reachable⟩
    simp only [a,eq,same_base e.reachable]
  let v := w + put (F ⊔ H) a
  have bound (i) (no : ¬mark F H i) (b : Ink) :
      frequency (F ⊔ H) v i (1, 1) ≤ frequency (F ⊔ H) w i b := by
    unfold v
    rw [frequency_put w p,show a i = _ from ite_eq_right no,
      ← add_assoc,ink_twice,zero_add,frequency_move (to_base _ i),frequency_move (to_base _ i) b]
    exact pick _ b (Finset.mem_univ _)
  refine ⟨v,t.change g m n p,bound,?_⟩
  intro u h i
  obtain ⟨k,s,eq⟩ := frequency_orbit g (pair_thin g m n) t.1.closed h.1.closed (t.same h)
  rw [eq]
  by_cases r : mark F H i
  · have one := s.2 i ((tip_iff m n).mpr r)
    unfold v
    rw [frequency_put w p,show a i = 0 from ite_eq_left r,one]
  exact bound _ r _

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
