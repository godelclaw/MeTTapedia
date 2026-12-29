import MettapediaFourColor.LocalPortFringeGate

/-!
# Six distinct neighbours between two regions of size at least two
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

open FourColor.Augment.Local.Port.Height.Flood (Fives)

variable [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)

omit [G.LocallyFinite] in
def beyond (G : SimpleGraph W) (s : Finset W) :=
  sᶜ \ edge G s

omit [G.LocallyFinite] in
theorem distant : x ∈ beyond G s ↔ x ∉ s ∧ ∀ y ∈ s, ¬ G.Adj x y := by
  simp [beyond,mem,Finset.Nonempty,mem_spokesIn]
  tauto

omit [G.LocallyFinite] in
theorem close_up (e : x ∈ edge G s) (h : ¬ (spokesIn G (beyond G s) x).Nonempty) :
    beyond G s ⊆ beyond G (Insert.insert x s) ∧
      (edge G (Insert.insert x s)).card < (edge G s).card := by
  have far : beyond G s ⊆ beyond G (Insert.insert x s) := by
    intro i hi
    have out := (Finset.mem_sdiff.mp hi).2
    obtain ⟨m,n⟩ := distant.mp hi
    apply distant.mpr
    refine ⟨by simp [m, show i ≠ x from fun eq => out (eq.symm ▸ e)],?_⟩
    intro j mj ij
    rcases Finset.mem_insert.mp mj with rfl|a
    · exact h ⟨i,mem_spokesIn.mpr ⟨hi,ij.symm⟩⟩
    exact n j a ij
  refine ⟨far,Finset.card_lt_card ⟨?_,fun sub =>
    (mem.mp (sub e)).1 (Finset.mem_insert_self _ _)⟩⟩
  intro i mi
  by_contra v
  have q : i ∈ beyond G s := Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr
    (fun a => (mem.mp mi).1 (Finset.mem_insert_of_mem a)),v⟩
  exact (Finset.mem_sdiff.mp (far q)).2 mi

include geo
theorem length (c : G.Preconnected) (two : 2 ≤ s.card) (big : 2 ≤ (beyond G s).card) :
    6 ≤ (edge G s).card := by
  let choices := (Finset.univ : Finset W).powerset.filter fun f =>
    2 ≤ f.card ∧ 2 ≤ (beyond G f).card
  have rule (f) : f ∈ choices ↔ 2 ≤ f.card ∧ 2 ≤ (beyond G f).card := by
    simp [choices]
  obtain ⟨a,ma,least⟩ := choices.exists_min_image (fun f => (edge G f).card)
    ⟨s,(rule s).mpr ⟨two,big⟩⟩
  refine le_trans ?_ (least s ((rule s).mpr ⟨two,big⟩))
  by_contra! h
  obtain ⟨aa,bb⟩ := (rule a).mp ma
  have touch (x) (mx : x ∈ edge G a) : (spokesIn G (beyond G a) x).Nonempty := by
    by_contra fail
    obtain ⟨incl,less⟩ := close_up mx fail
    exact less.not_ge (least _ ((rule _).mpr
      ⟨aa.trans (Finset.card_le_card (Finset.subset_insert x a)),
       bb.trans (Finset.card_le_card incl)⟩))
  have a_ne : a ≠ Finset.univ := by
    obtain ⟨i,m⟩ := Finset.card_pos.mp (by omega : 0 < (beyond G a).card)
    exact fun eq => (distant.mp m).1 (eq.symm ▸ Finset.mem_univ _)
  obtain ⟨i,mi,j,e,o⟩ := exposed c (Finset.card_pos.mp (by omega : 0 < a.card)) a_ne
  have nz : (edge G a).Nonempty := ⟨j,mem.mpr ⟨o,i,mem_spokesIn.mpr ⟨mi,e.symm⟩⟩⟩
  have far x (m : x ∈ edge G a) : 3 ≤ (spokesIn G aᶜ x).card := by
    obtain ⟨y,k⟩ := touch x m
    obtain ⟨v,l⟩ := mem_spokesIn.mp k
    exact room geo l (distant.mp v).1 (fun z yz mz => (distant.mp v).2 z mz yz)
  obtain ⟨_,_,_,v,_,star⟩ := short_ring geo (by omega) nz (fun x mx => ends geo mx (far x mx))
  apply clamped geo aa bb c (fun _ m k => (distant.mp k).1 m)
    (fun _ m k => (mem.mp k).1 m) (fun _ k => (Finset.mem_sdiff.mp k).2)
    (fun _ _ m k l => mem.mpr ⟨l,_,mem_spokesIn.mpr ⟨m,k.symm⟩⟩) ?_
    (fun _ m => (mem.mp m).2) touch star
  intro x y m k l
  exact Classical.byContradiction fun n => l (Finset.mem_sdiff.mpr
    ⟨Finset.mem_compl.mpr (fun z => (distant.mp m).2 y z k),n⟩)

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
