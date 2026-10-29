import MettapediaFourColor.FacialStripRoutingExamples
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A component can leave two correction branches after a hole exchange

The existing fifteen-vertex spherical strip supplies one complete partial
field. Exchanging its cap hole with a degree-six neighbour and switching
through the old hole can be reproduced by an old-star batch, the same
exchange, and two correction components. The last two components cannot
be replaced by one switch of that colour pair.

This rejects a one-correction bound for this exact surgery rule. It does
not reject another factorization, strip repair or a strategy which handles
both branches. No new graph or colouring-answer table is used.
-/
namespace FourColor.HoleComponentSurgeryExample
open Color SimpleGraph FacialHoleExamples
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open Mettapedia.GraphTheory.FourColor
set_option maxRecDepth 16384

def oldGraph : SimpleGraph (Fin 14) := straight.comap (13 : Fin 15).succAbove
def newGraph : SimpleGraph (Fin 14) := straight.comap (10 : Fin 15).succAbove
instance : DecidableRel oldGraph.Adj := by unfold oldGraph; infer_instance
instance : DecidableRel newGraph.Adj := by unfold newGraph; infer_instance

def oldValues : Fin 3 → Fin 15 → Color :=
  ![![c0,c3,c1,c3,c1,c3,c1,c0,c3,c2,c0,c1,c2,c0,c2],
    ![c1,c3,c0,c3,c1,c3,c0,c1,c3,c2,c1,c0,c2,c0,c2],
    ![c1,c3,c0,c3,c0,c3,c0,c1,c3,c2,c1,c0,c2,c0,c2]]

def newValues : Fin 4 → Fin 15 → Color :=
  ![![c0,c3,c1,c3,c1,c3,c1,c0,c3,c2,c0,c1,c2,c0,c2],
    ![c1,c3,c0,c3,c0,c3,c0,c1,c3,c2,c0,c0,c2,c1,c2],
    ![c0,c3,c0,c3,c0,c3,c1,c0,c3,c2,c0,c1,c2,c1,c2],
    ![c0,c3,c1,c3,c0,c3,c1,c0,c3,c2,c0,c1,c2,c1,c2]]

def oldField (i : Fin 3) : oldGraph.Coloring Color :=
  .mk (fun v => oldValues i ((13 : Fin 15).succAbove v))
    (fun {u v} edge => (by decide +kernel : ∀ i u v, oldGraph.Adj u v →
      oldValues i ((13 : Fin 15).succAbove u) ≠
      oldValues i ((13 : Fin 15).succAbove v)) i u v edge)
def newField (i : Fin 4) : newGraph.Coloring Color :=
  .mk (fun v => newValues i ((10 : Fin 15).succAbove v))
    (fun {u v} edge => (by decide +kernel : ∀ i u v, newGraph.Adj u v →
      newValues i ((10 : Fin 15).succAbove u) ≠
      newValues i ((10 : Fin 15).succAbove v)) i u v edge)

private def Cert {V : Type} {H : SimpleGraph V} (C : H.Coloring Color)
    (root : V) (chain : List V) : Prop :=
  root ∈ chain ∧ chain.IsChain H.Adj ∧
  (∀ x ∈ chain, C x = c0 ∨ C x = c1) ∧
  (∀ x ∈ chain, ∀ y, H.Adj x y → (C y = c0 ∨ C y = c1) → y ∈ chain)
private instance {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (C : H.Coloring Color) (root : V) (chain : List V) :
    Decidable (Cert C root chain) := by unfold Cert; infer_instance

private noncomputable def certifiedStep {V : Type} [DecidableEq V]
    {H : SimpleGraph V} (C D : H.Coloring Color) (root : V) (chain : List V)
    (cert : Cert C root chain)
    (same : ∀ v, (if v ∈ chain then Equiv.swap c0 c1 (C v) else C v) = D v) :
    Step C D := by
  let K := (C.bicoloredSubgraph c0 c1).connectedComponentMk
    ⟨root,cert.2.2.1 root cert.1⟩
  have equal : C.swapOnKempeComponent c0 c1 K = D := by
    apply DFunLike.ext
    intro v
    rw [C.swap_apply_of_chain c0 c1 K chain cert.2.1 cert.2.2.1 cert.2.2.2
      cert.1 (C.mem_kempeComponentSet_self (cert.2.2.1 root cert.1)) v]
    exact same v
  exact cast (congrArg (Step C) equal) (.switch C c0 c1 K)

def oldTour : List (Fin 14) := [0,11,10,2,10,11,7,6,7,11,0]
def splitTour : List (Fin 14) := [0,10,7,6,7,10,0]
def targetTour : List (Fin 14) := [4,12,4]
private theorem old_cert : Cert (oldField 0) 0 oldTour := by decide +kernel
private theorem split_cert : Cert (newField 1) 0 splitTour := by decide +kernel

noncomputable def oldBatch : History (oldField 0) (oldField 2) :=
  .cons (certifiedStep (oldField 0) (oldField 1) 0 oldTour old_cert (by decide +kernel))
    (.cons (certifiedStep (oldField 1) (oldField 2) 4 [4]
      (by decide +kernel) (by decide +kernel)) (.refl _))
noncomputable def targetSwitch : Step (newField 0) (newField 3) :=
  certifiedStep _ _ 12 targetTour (by decide +kernel) (by decide +kernel)
noncomputable def corrections : History (newField 1) (newField 3) :=
  .cons (certifiedStep (newField 1) (newField 2) 0 splitTour split_cert (by decide +kernel))
    (.cons (certifiedStep (newField 2) (newField 3) 2 [2]
      (by decide +kernel) (by decide +kernel)) (.refl _))
theorem old_batch_length : oldBatch.length = 2 := rfl
theorem corrections_length : corrections.length = 2 := rfl

def oldDeletion : oldGraph ≃g FacialHoleExchange.Deleted straight 13 where
  toEquiv := finSuccAboveEquiv 13
  map_rel_iff' := by rfl
def newDeletion : newGraph ≃g FacialHoleExchange.Deleted straight 10 where
  toEquiv := finSuccAboveEquiv 10
  map_rel_iff' := by rfl
def oldNative (i : Fin 3) := (oldField i).comp oldDeletion.symm.toHom
def newNative (i : Fin 4) := (newField i).comp newDeletion.symm.toHom
private theorem oldNative_eval (i : Fin 3) (v : {v : Fin 15 // v ≠ 13}) :
    oldNative i v = oldValues i v := by
  change oldValues i ((13 : Fin 15).succAbove (oldDeletion.symm v)) = oldValues i v
  exact congrArg (oldValues i) (congrArg Subtype.val (oldDeletion.apply_symm_apply v))
private theorem newNative_eval (i : Fin 4) (v : {v : Fin 15 // v ≠ 10}) :
    newNative i v = newValues i v := by
  change newValues i ((10 : Fin 15).succAbove (newDeletion.symm v)) = newValues i v
  exact congrArg (newValues i) (congrArg Subtype.val (newDeletion.apply_symm_apply v))
private theorem unique (i : Fin 3) (allowed : i = 0 ∨ i = 2) :
    ∀ v : {v : Fin 15 // v ≠ 13}, straight.Adj 13 v →
      oldNative i v = oldNative i ⟨10,by decide +kernel⟩ → v = ⟨10,by decide +kernel⟩ := by
  intro v edge same
  rw [oldNative_eval,oldNative_eval] at same
  exact Subtype.ext ((by decide +kernel : ∀ i v, (i = 0 ∨ i = 2) → v ≠ 13 → straight.Adj 13 v →
    oldValues i v = oldValues i 10 → v = 10) i v.val allowed v.property edge same)

theorem exchange_initial : FacialHoleExchange.exchange (oldNative 0)
    ⟨10,by decide +kernel⟩ (unique 0 (Or.inl rfl)) = newNative 0 := by
  apply DFunLike.ext
  intro v
  rw [newNative_eval]
  by_cases hit : v.val = 13
  · have veq : v = ⟨13,by decide +kernel⟩ := Subtype.ext hit
    rw [veq,FacialHoleExchange.exchange_hole,oldNative_eval]
    decide +kernel
  · rw [FacialHoleExchange.exchange_retains _ _ _ v.val hit v.property,oldNative_eval]
    exact (by decide +kernel : ∀ v, v ≠ 13 → v ≠ 10 → oldValues 0 v = newValues 0 v)
      v.val hit v.property

theorem exchange_batch : FacialHoleExchange.exchange (oldNative 2)
    ⟨10,by decide +kernel⟩ (unique 2 (Or.inr rfl)) = newNative 1 := by
  apply DFunLike.ext
  intro v
  rw [newNative_eval]
  by_cases hit : v.val = 13
  · have veq : v = ⟨13,by decide +kernel⟩ := Subtype.ext hit
    rw [veq,FacialHoleExchange.exchange_hole,oldNative_eval]
    decide +kernel
  · rw [FacialHoleExchange.exchange_retains _ _ _ v.val hit v.property,oldNative_eval]
    exact (by decide +kernel : ∀ v, v ≠ 13 → v ≠ 10 → oldValues 2 v = newValues 1 v)
      v.val hit v.property

/-- The two residual components cannot be replaced by one switch of this
same colour pair. No minimality claim over other pairs or programs is made. -/
theorem not_one_correction :
    ¬ ∃ K : ((newField 1).bicoloredSubgraph c0 c1).ConnectedComponent,
      (newField 1).swapOnKempeComponent c0 c1 K = newField 3 := by
  rintro ⟨K,same⟩
  have changed (v : Fin 14) (different : newField 1 v ≠ newField 3 v) :
      v ∈ (newField 1).kempeComponentSet c0 c1 K := by
    by_contra outside
    have value := congrArg (fun C : newGraph.Coloring Color => C v) same
    rw [(newField 1).swapOnKempeComponent_apply_of_not_mem outside] at value
    exact different value
  have at0 := changed 0 (by decide +kernel)
  have at2 := changed 2 (by decide +kernel)
  have member := ((newField 1).kempe_component_iff_mem_chain c0 c1 K splitTour
    split_cert.2.1 split_cert.2.2.1 split_cert.2.2.2 split_cert.1 at0 2).mp at2
  exact (by decide +kernel : (2 : Fin 14) ∉ splitTour) member

/-- Each selected component meets the stated current hole's star.
The second tour uses the coordinates of the graph with vertex ten deleted. -/
theorem component_roots_are_local :
    straight.Adj 13 10 ∧ straight.Adj 13 4 ∧
    straight.Adj 10 ((10 : Fin 15).succAbove 10) ∧ straight.Adj 10 2 ∧
    (10 : Fin 14) ∈ oldTour ∧ (10 : Fin 14) ∈ splitTour := by
  decide +kernel

/-- One native strip, the same input field, both physical batches and the
failed one-correction assertion. The exterior has low-degree vertices;
this is not a minimal-counterexample obstruction. -/
theorem physical_two_correction_obstruction :
    (SimpleGraphBridge.rotationHypermap straightRotation).Planar ∧
    (∀ v ∈ straightCore,
      (straightStars v).length = if v=9 ∨ v=13 then 5 else 6) ∧
    Nonempty (History (oldField 0) (oldField 2)) ∧
    Nonempty (Step (newField 0) (newField 3)) ∧
    Nonempty (History (newField 1) (newField 3)) ∧
    (FacialHoleExchange.exchange (oldNative 0)
      ⟨10,by decide +kernel⟩ (unique 0 (Or.inl rfl)) = newNative 0) ∧
    (FacialHoleExchange.exchange (oldNative 2)
      ⟨10,by decide +kernel⟩ (unique 2 (Or.inr rfl)) = newNative 1) ∧
    ¬ (∃ K : ((newField 1).bicoloredSubgraph c0 c1).ConnectedComponent,
      (newField 1).swapOnKempeComponent c0 c1 K = newField 3) :=
  ⟨straight_planar,straight_profile,⟨oldBatch⟩,⟨targetSwitch⟩,⟨corrections⟩,
    exchange_initial,exchange_batch,not_one_correction⟩

end FourColor.HoleComponentSurgeryExample
