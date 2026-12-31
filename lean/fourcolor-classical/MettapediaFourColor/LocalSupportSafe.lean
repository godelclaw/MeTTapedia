import MettapediaFourColor.LocalSupportThin

/-!
# Which exterior assignments extend through a thin subgraph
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

variable {b z : Sym2 V → Ink} {t a : V → Ink}

def Safe (M : SimpleGraph V) (z : Sym2 V → Ink) :=
  ∀ i, ∃ c : Ink, ∀ j, M.Reachable i j →
    (Tip M j → c = 0) ∧ ∀ k, M.Adj j k → c ≠ z s(j, k)

def Extends (G M : SimpleGraph V) (b : Sym2 V → Ink) :=
  ∃ k, Sound G k ∧ Agrees G M b k

theorem uniform (s : Shift M a) (r : M.Reachable i j) : a i = a j := by
  rw [reachable_iff_reflTransGen] at r
  induction r with
  | refl => rfl
  | tail _ e ih => exact ih.trans (s.1 e)

theorem Safe.collect (p : Safe M z) :
    ∃ a, Shift M a ∧ ∀ ⦃i j⦄, M.Adj i j → a i ≠ z s(i, j) := by
  choose c ok using p
  let a := fun i => c (base M i)
  refine ⟨a,⟨fun _ _ e => congrArg c (same_base e.reachable),?_⟩,?_⟩
  · intro i
    exact (ok _ _ (to_base M i).symm).1
  intro i j e
  exact (ok _ _ (to_base M i).symm).2 _ e

variable [Fintype V] [DecidableRel G.Adj]

theorem Thin.necessary (h : Thin G M) (g : Geometry G)
    (ok : Extends G M b) (y : Boundary G z 0) (fix : Agrees G M b z) : Safe M z := by
  obtain ⟨k,s,r⟩ := ok
  have law : Free G M (z+k) := by
    refine ⟨by simpa only [zero_add] using y.add s.1,?_⟩
    intro i j e
    rw [Pi.add_apply,fix e.1 e.2,r e.1 e.2,ink_twice]
  obtain ⟨a,p,val⟩ := h.split g law
  intro i
  refine ⟨a i,?_⟩
  intro j reach
  rw [uniform p reach]
  refine ⟨p.2 _,?_⟩
  intro l e
  rw [← val e, Pi.add_apply]
  simpa using s.2 (h.sub e)

theorem Thin.sufficient (h : Thin G M) (g : Geometry G)
    (off : ∀ ⦃i j⦄, (G \ M).Adj i j → b s(i, j) ≠ 0)
    (y : Boundary G z 0) (fix : Agrees G M b z) (ok : Safe M z) :
    Extends G M b := by
  obtain ⟨a,p,ne⟩ := ok.collect
  obtain ⟨law,zero⟩ := h.place g p
  have eq : Agrees G M b (z + put M a) := by
    intro i j e v
    rw [Pi.add_apply,zero ⟨e,v⟩,add_zero,fix e v]
  refine ⟨z + put M a,⟨by simpa only [zero_add] using y.add law,?_⟩,eq⟩
  intro i j e
  by_cases r : M.Adj i j
  · rw [Pi.add_apply,put_at p.1,ite_eq_left r,Ne,ink_zero]
    exact (ne r).symm
  rw [eq e r]
  exact off ⟨e,r⟩

/-- Construct the ordinary linear extension first. *Any* such extension
can be used in the test. It may have zeros on the unspecified edges. -/
theorem Thin.criterion (h : Thin G M) (g : Geometry G) (load : Boundary G b t)
    (off : ∀ ⦃i j⦄, (G \ M).Adj i j → b s(i, j) ≠ 0) :
    Extends G M b ↔ Balanced M t ∧
      ∀ z, Boundary G z 0 → Agrees G M b z → Safe M z := by
  constructor
  · intro ok
    refine ⟨?_,fun _ y r => h.necessary g ok y r⟩
    obtain ⟨k,s,r⟩ := ok
    exact (completion g h.sub load).mp ⟨k,s.1,r⟩
  rintro ⟨parity,test⟩
  obtain ⟨z,y,r⟩ := (completion g h.sub load).mpr parity
  exact h.sufficient g off y r (test z y r)

theorem Extends.finish (g : Geometry G) (q : Extends G M b) :
    TaitColorable G := by
  obtain ⟨_,s,_⟩ := q
  obtain ⟨f,_,k,w⟩ := s.ready g (a := (1,0)) (b := (0,1))
    (by decide) (by decide) (by decide)
  exact duet_finish g f k w

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
