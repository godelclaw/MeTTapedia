import MettapediaFourColor.LocalSupportDelta

/-!
# Counting overlaps on a whole component without naming its orientation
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

def frequency (M : SimpleGraph V) (w : Sym2 V → Ink) (i : V) (c : Ink) : ℕ :=
  (Finset.univ.filter fun e : Sym2 V =>
    ∃ j k, M.Reachable i j ∧ M.Adj j k ∧ e = s(j, k) ∧ w e = c).card

theorem frequency_move (r : M.Reachable i j) (c : Ink) :
    frequency M w i c = frequency M w j c := by
  have eq : M.Reachable i = M.Reachable j := funext fun _ =>
    propext ⟨fun p => r.symm.trans p,fun p => r.trans p⟩
  unfold frequency
  congr 1
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,eq]

theorem frequency_zero {c : Ink} :
    frequency M w i c = 0 ↔
      ∀ j k, M.Reachable i j → M.Adj j k → w s(j, k) ≠ c := by
  simp only [frequency,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact fun a j k r e q => a _ ⟨_,_,r,e,rfl,q⟩
  rintro a _ ⟨j,k,r,e,rfl,q⟩
  exact a j k r e q

theorem frequency_add {c : Ink}
    (h : ∀ ⦃j k⦄, M.Reachable i j → M.Adj j k → z s(j, k) = w s(j, k) + c)
    (u : Ink) : frequency M z i u = frequency M w i (u+c) := by
  unfold frequency
  congr 1
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have step : ∀ x y v : Ink, x + v = y ↔ x = y + v := by decide +kernel
  constructor
  · rintro ⟨j,k,r,d,rfl,p⟩
    exact ⟨_,_,r,d,rfl,(step ..).mp ((h r d).symm.trans p)⟩
  rintro ⟨j,k,r,d,rfl,p⟩
  exact ⟨_,_,r,d,rfl,(h r d).trans ((step ..).mpr p)⟩

theorem frequency_put {a : V → Ink} (w : Sym2 V → Ink) (s : Shift M a) (i : V)
    (c : Ink) : frequency M (w+put M a) i c = frequency M w i (c+a i) := by
  apply frequency_add
  intro j k r e
  rw [Pi.add_apply,put_at s.1,ite_eq_left e,uniform s r]

variable [DecidableRel G.Adj]

theorem frequency_orbit (g : Geometry G) (h : Thin G M) (l : Boundary G w 0)
    (r : Boundary G z 0) (fix : Agrees G M w z) :
    ∃ a, Shift M a ∧ ∀ i c, frequency M z i c = frequency M w i (c+a i) := by
  have b : Free G M (z+w) := by
    refine ⟨by simpa only [zero_add] using r.add l,?_⟩
    intro i j e
    rw [Pi.add_apply,fix e.1 e.2,ink_twice]
  obtain ⟨a,p,val⟩ := h.split g b
  refine ⟨a,p,?_⟩
  intro i c
  apply frequency_add
  intro j k t e
  rw [uniform p t,← val e,Pi.add_apply,add_left_comm,ink_twice,add_zero]

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
