import MettapediaFourColor.TwoTipChordSectors
import MettapediaFourColor.BalancedFiveCycleSupply
import MettapediaFourColor.TwoTipPentagonalContinuation

/-!
# Geometric selection of the admitted two-tip pentagonal cut

An actual rigid chord in the distinct-extra outer disk fixes the choice
of rim contacts through its star turns. They are opposite in the hub
rotation. The short sectors alternate across the two shores, supplying
the exact degree profiles consumed by the complete joint reconstruction.
-/
namespace FourColor.TwoTipBalancedCut

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence EulerianSphere
open TwoTipHatChordSupply (rim boundary NoFour Rigid)
open TwoTipOuterIncidence (slot kIndex circuit tip extraAt incidentBefore incidentAfter)
open TwoTipOuterDisk (cap cap_lower cap_ordinary cap_ordinary_degree toBefore toAfter)
open TwoTipOuterChord (diskRotation dart)
open FiveCycleNativePorts (forward)
open FiveCycleNativeDegreeSum (backward)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G) (noFour : NoFour N)
  (distinct : extraAt N 0 ≠ extraAt N (tip N))

local notation "D" => diskRotation N
local notation "P" => circuit N
local notation "r" => rim N
local notation "B" => boundary N
local notation "S" => cap N noFour distinct
local notation "hub" => N.d.fst
local notation "around" => WheelNeighborhood.around N.rotation

private def contact (i : Fin 10) (after : Bool) : Fin 10 := if after then i + 1 else i

private theorem contact_order : ∀ i : Fin 10, ∀ after : Bool,
    let j := i + 5
    let p := contact i after
    let q := contact j after
    (p = i ∨ p = i + 1) ∧ (q = j ∨ q = j + 1) ∧ p ≠ j ∧ p ≠ j + 1 ∧
    q ≠ i ∧ q ≠ i + 1 ∧ p ≠ q ∧ q ≠ p - 1 ∧ q ≠ p + 1 ∧ q = p + 5 := by
  decide +kernel

omit [Fintype V] [DecidableEq V] in
private theorem same_dart (d e : G.Dart) (source : d.fst = e.fst) (target : d.snd = e.snd) :
    d = e := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext source target

private theorem hub_half (p : Fin 10) (d e : G.Dart)
    (first : d.fst = hub ∧ d.snd = r (p + 5)) (last : e.fst = hub ∧ e.snd = r p) :
    around d 5 = e := by
  have atStart : d = around N.d (p + 5).val := same_dart _ _
    (first.1.trans (WheelNeighborhood.around_fst _ _ _).symm) first.2
  have atTarget : e = around N.d p.val := same_dart _ _
    (last.1.trans (WheelNeighborhood.around_fst _ _ _).symm) last.2
  have cycle := FacialStarCompletion.pow_degree N.rotation N.sphere.cyclic N.d
  change (N.rotation.vertexRotation ^ G.degree hub) N.d = N.d at cycle
  have ten : G.degree hub = 10 := (G.degree_instance_independent _ _ _).trans N.arity
  rw [ten] at cycle
  have times : ∀ p : Fin 10, 5 + (p + 5).val = p.val ∨ 5 + (p + 5).val = p.val + 10 :=
    by decide +kernel
  rw [atStart,atTarget]
  simp only [WheelNeighborhood.around,← Perm.mul_apply,← pow_add]
  rcases times p with eq | eq
  · rw [eq]
  · rw [eq,pow_add,Perm.mul_apply,cycle]

private theorem profile (v : V) (notHub : v ≠ hub) : G.degree v = 5 ∨ G.degree v = 6 := by
  rw [G.degree_instance_independent v _ _]
  exact N.profile v notHub

private def ChordTurns (a b : Fin 12) (d : G.Dart) (after : Bool) : Prop :=
  if after then around d 2 = toAfter N a ∧ around d.symm 2 = toAfter N b
  else around (toBefore N a) 2 = d ∧ around (toBefore N b) 2 = d.symm

include noFour in
private theorem with_contacts (a b : Fin 12) (i j : Fin 10) (atA : slot (kIndex N) a = .inl i)
    (atB : slot (kIndex N) b = .inl j) (opposite : j = i + 5)
    (rigidI : Rigid N.k i) (rigidJ : Rigid N.k j)
    (link : G.Adj (P a) (P b)) (sixA : G.degree (P a) = 6) (sixB : G.degree (P b) = 6)
    (after : Bool) (turns : ChordTurns N a b ⟨(P a, P b), link⟩ after) :
    TwoTipPentagonalContinuation.HasCut N := by
  let d : G.Dart := ⟨(P a,P b),link⟩
  let p := contact i after
  let q := contact j after
  have aHat : P a = B i := by simp only [circuit,atA,TwoTipOuterIncidence.label,Sum.elim_inl]
  have bHat : P b = B j := by simp only [circuit,atB,TwoTipOuterIncidence.label,Sum.elim_inl]
  have closing : G.Adj (B i) (B j) := by rwa [aHat,bHat] at link
  obtain ⟨pi,qj,pj,pjNext,qi,qiNext,pq,qPrev,qNext,half⟩ :=
    show (p = i ∨ p = i + 1) ∧ (q = j ∨ q = j + 1) ∧ p ≠ j ∧ p ≠ j + 1 ∧
      q ≠ i ∧ q ≠ i + 1 ∧ p ≠ q ∧ q ≠ p - 1 ∧ q ≠ p + 1 ∧ q = p + 5 from by
        simpa only [opposite,p,q] using contact_order i after
  obtain ⟨C,h,c1,c2,c3,c4⟩ := TwoTipHatChordSupply.specified N noFour i j p q closing
    pi qj pj pjNext qi qiNext pq qPrev qNext
  have aCut : C 2 = P a := c2.trans aHat.symm
  have bCut : C 3 = P b := c3.trans bHat.symm
  have noFill := TwoTipHatChordSupply.unfilled_of_rigid N noFour i j rigidI rigidJ
    (fun eq => closing.ne (congrArg B eq)) C h c2 c3
  obtain ⟨side,cut,inside,outside,selected⟩ := BalancedFiveCycleSupply.oriented_cut
    N.rotation N.sphere C (fun v => (by decide : 3 ≤ 5).trans
      (TwoTipPentagonalContinuation.lower N v))
  have fiveTen : G.degree (C 0) = 10 := by
    rw [h]
    exact (G.degree_instance_independent _ _ _).trans N.arity
  have halves : around (backward C 0) 5 = forward C 0 :=
    hub_half N p _ _ ⟨h,c4.trans (congrArg r half)⟩ ⟨h,c1⟩
  have lowOne : G.degree (C 1) = 5 ∨ G.degree (C 1) = 6 :=
    profile N _ (c1 ▸ (WheelNeighborhood.adjacent N.rotation N.d p).ne.symm)
  have lowFour : G.degree (C 4) = 5 ∨ G.degree (C 4) = 6 :=
    profile N _ (c4 ▸ (WheelNeighborhood.adjacent N.rotation N.d q).ne.symm)
  have highTwo : G.degree (C 2) = 6 := by rw [aCut]; exact sixA
  have highThree : G.degree (C 3) = 6 := by rw [bCut]; exact sixB
  have diag : forward C 2 = d := same_dart _ _ aCut bCut
  have revDiag : backward C 3 = d.symm := same_dart _ _ bCut aCut
  have occurrence (back : Bool) (one : BalancedFiveCycleSupply.Short N.rotation C back 1)
      (two : BalancedFiveCycleSupply.Short N.rotation C (!back) 2)
      (three : BalancedFiveCycleSupply.Short N.rotation C back 3)
      (four : BalancedFiveCycleSupply.Short N.rotation C (!back) 4) :
      TwoTipPentagonalContinuation.HasCut N := by
    obtain ⟨left,right⟩ := BalancedFiveCycleSupply.profiles N.rotation N.sphere C side cut
      selected fiveTen halves lowOne highTwo highThree lowFour back one two three four
    refine ⟨C,h,side,cut,inside,outside,?_,left,right⟩
    rintro ⟨v,five,fill⟩
    exact noFill ⟨v,(G.degree_instance_independent v _ _).trans five,fill⟩
  cases after
  · have pHere : C 1 = r i := c1
    have qHere : C 4 = r j := c4
    have prevA : backward C 2 = toBefore N a := same_dart _ _ aCut (by
      change C 1 = r (incidentBefore N a)
      simpa only [incidentBefore,atA,Sum.elim_inl,id_eq] using pHere)
    have prevB : forward C 3 = toBefore N b := same_dart _ _ bCut (by
      change C 4 = r (incidentBefore N b)
      simpa only [incidentBefore,atB,Sum.elim_inl,id_eq] using qHere)
    change around (toBefore N a) 2 = d ∧ around (toBefore N b) 2 = d.symm at turns
    apply occurrence true
    · exact TwoTipChordSectors.rim_outgoing N i _ _ ⟨pHere,c2⟩ ⟨pHere,h⟩
    · change around (backward C 2) 2 = forward C 2
      rw [prevA,diag]
      exact turns.1
    · change around (forward C 3) 2 = backward C 3
      rw [prevB,revDiag]
      exact turns.2
    · exact TwoTipChordSectors.rim_outgoing N j _ _ ⟨qHere,c3⟩ ⟨qHere,h⟩
  · have pNext : C 1 = r (i + 1) := c1
    have qNext : C 4 = r (j + 1) := c4
    have nextA : backward C 2 = toAfter N a := same_dart _ _ aCut (by
      change C 1 = r (incidentAfter N a)
      simpa only [incidentAfter,atA,Sum.elim_inl] using pNext)
    have nextB : forward C 3 = toAfter N b := same_dart _ _ bCut (by
      change C 4 = r (incidentAfter N b)
      simpa only [incidentAfter,atB,Sum.elim_inl] using qNext)
    change around d 2 = toAfter N a ∧ around d.symm 2 = toAfter N b at turns
    apply occurrence false
    · exact TwoTipChordSectors.rim_incoming N (i + 1) _ _ ⟨pNext,h⟩
        ⟨pNext,by rwa [add_sub_cancel_right]⟩
    · change around (forward C 2) 2 = backward C 2
      rw [diag,nextA]
      exact turns.1
    · change around (backward C 3) 2 = forward C 3
      rw [revDiag,nextB]
      exact turns.2
    · exact TwoTipChordSectors.rim_incoming N (j + 1) _ _ ⟨qNext,h⟩
        ⟨qNext,by rwa [add_sub_cancel_right]⟩

include noFour distinct in
theorem supplied_of_rigid (i j : Fin 10)
    (rigidI : Rigid N.k i) (rigidJ : Rigid N.k j) (closing : G.Adj (B i) (B j)) :
    TwoTipPentagonalContinuation.HasCut N := by
  obtain ⟨a,atA⟩ := TwoTipOuterIncidence.slot_surjective (kIndex N) (.inl i)
  obtain ⟨b,atB⟩ := TwoTipOuterIncidence.slot_surjective (kIndex N) (.inl j)
  have link : G.Adj (P a) (P b) := by
    simpa only [circuit,atA,atB,TwoTipOuterIncidence.label,Sum.elim_inl] using closing
  obtain ⟨span,opposite⟩ := TwoTipOuterChord.antipodal N noFour distinct a b i j atA atB
    rigidI rigidJ link
  have backSpan : a = b + 6 := by
    rw [span]
    exact (by decide +kernel : ∀ a : Fin 12, a = (a + 6) + 6) a
  have far (u v : Fin 12) (offset : v = u + 6) : v ≠ u - 1 ∧ v ≠ u + 1 := by
    rw [offset]
    exact (by decide +kernel : ∀ u : Fin 12, u + 6 ≠ u - 1 ∧ u + 6 ≠ u + 1) u
  let q := dart N noFour distinct a b link
  have aLow := cap_ordinary N noFour distinct a i atA
  have bLow := cap_ordinary N noFour distinct b j atB
  have aFour := DiskBoundaryShortChord.endpoint_four D S (cap_lower N noFour distinct) a b
    q rfl rfl (far a b span) aLow bLow
  have bFour := DiskBoundaryShortChord.endpoint_four D S (cap_lower N noFour distinct) b a
    ((D).alpha q) rfl (by rw [(D).alpha_involutive]; rfl) (far b a backSpan) bLow aLow
  have sixA : G.degree (P a) = 6 := by
    have count := cap_ordinary_degree N noFour distinct a i atA
    rw [aFour] at count
    exact (G.degree_instance_independent (P a) _ _).trans count
  have sixB : G.degree (P b) = 6 := by
    have count := cap_ordinary_degree N noFour distinct b j atB
    rw [bFour] at count
    exact (G.degree_instance_independent (P b) _ _).trans count
  rcases DiskBoundaryShortChord.aligned D S (cap_lower N noFour distinct) a b q rfl rfl
      (far a b span) aLow bLow with first | last
  · apply with_contacts N noFour a b i j atA atB opposite rigidI rigidJ link
      sixA sixB false
    exact ⟨TwoTipChordSectors.before_sector N noFour distinct a b link first.1,
      TwoTipChordSectors.before_sector N noFour distinct b a link.symm first.2⟩
  · apply with_contacts N noFour a b i j atA atB opposite rigidI rigidJ link
      sixA sixB true
    exact ⟨TwoTipChordSectors.after_sector N noFour distinct a b link span last.1,
      TwoTipChordSectors.after_sector N noFour distinct b a link.symm backSpan last.2⟩

include noFour distinct in
theorem supplied (_positive : 1 ≤ N.k) (_proper : N.k ≤ 3) (i j : Fin 10)
    (rigidI : Rigid N.k i) (rigidJ : Rigid N.k j) (closing : G.Adj (B i) (B j)) :
    TwoTipPentagonalContinuation.HasCut N :=
  supplied_of_rigid N noFour distinct i j rigidI rigidJ closing

end
end FourColor.TwoTipBalancedCut
