import Mettapedia.GraphTheory.FourColor.L0BlueWindow

/-! # Local meanings of the blue-window balance rows

Each exchange row records a local saturated selection, a mate-closed
set of exterior contacts and an optional global swap of the same pair.
Partition rows enumerate the possible actual exterior matching.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueCountRows

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24HexagonPairingTargetAwareBoundary
open L0BlueWindow Compositional.CyclicBoundaryMatching
open Compositional.FiniteCountCancellation

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def commandData : Array Nat := #[6825768235761793,6825768185233664,6825905624186888,6825905624187144,6826043063140368,6826043063140624,6826180502093976,6826180502094104,6826317941047456,6826317941047584,6826455380000952,6826455380001080,6826592818954432,6826592818954560,6826730257908040,6826867780811473,6826867696861520,6827005135814880,6827005135815008,6827142658718449,6827142574768496,6827280013721848,6827280013721976,645509869877916790949937412,642406911928468126509826308,777456123661277088394053892,645509812232018169662800132,639305049254590125818511620,774354260987399087702739204,639304530439983696359457028,52272177386481192263376396,52271696618284368737075212,12359684156447584991390987,12355014824354198911460619,758113310546882682985449740,12359626510373042247281931,12350749014787841175889163,12350230200110908761287947,755011447873004682294135052,296963331035230612040971,292293998941707093157131,12840765442059212492135955,12496099558257269659672083,12437722530793144008842771,803725400656609702708316436,803721134847219266429716756,794285843155893132338465044,399200631307874515285967004,12361575235950732597472539,854829267197596445832317212,12361517589875777536503067,851727404523577157896833308,298854410537278706494747,8940425939140356274651299,12302345046574027304403107,5830650764764550612975779,5452434865178424744411299,921393035487171501998934308,921354727364514539349674276,910287657444873854001547556,909330314662146038273607972,7520435356140552058831019,529776389437295351398858794,281834695058793693380659,909394051045189620221409970,611950983809179652597088444,7384277632289917804478651,780909561677652059339358524,777806603728203394899247420,780909504031753438052221244,774704741054325394207932732,774704222239718964748878140,552273523144709426712281284,12359684156458854985575747,12355014824365468905645379,12359626510384312241466691,12350749014799111170073923,12350230200122178755472707,296963331046500606225731,292293998952977087341891,823072883102969987342532940,7520411721254517981839691,4417453771735484797550923,4375429782892705891813707,823072825457071400398204236,7520354075179974834258251,823063429146914820028476748,1315591097646377873703243,1273567108803598967966027,1315072282969579670470987,252691745319467069804182218,549119202551208376906349274,1235174822703754727456875,921456771870191014866059636,921456714224292425736629620,921350400450154832292982132,8940612424208282034372987,4277303768951645131506043,3728470474663258335938939,8940554778133738886791547,626607800574151412091259,1171114180456023588864379]
def entry (r : Fin 102) (field : Nat) : Nat :=
  let code := commandData[r.val]!
  match field with
  | 0 => (code / 1) % 8
  | 1 => (code / 8) % 16
  | 2 => (code / 128) % 4
  | 3 => (code / 512) % 262144
  | 4 => (code / 134217728) % 512
  | 5 => (code / 68719476736) % 2
  | 6 => (code / 137438953472) % 256
  | 7 => (code / 35184372088832) % 256
  | 8 => (code / 9007199254740992) % 4
  | 9 => (code / 36028797018963968) % 536870912
  | 10 => (code / 19342813113834066795298816) % 16
  | 11 => (code / 309485009821345068724781056) % 4
  | _ => 0
def sourceProfile (r : Fin 102) : Fin 16 := Fin.ofNat 16 (entry r 1)
def moving (r : Fin 102) : Fin 3 := Fin.ofNat 3 (entry r 2)
def source (r : Fin 102) : Nat := entry r 6
def target (r : Fin 102) : Nat := entry r 7
def targetProfile (r : Fin 102) : Fin 16 := Fin.ofNat 16 (entry r 10)
def complemented (r : Fin 102) : Bool := entry r 5 = 1

def selected (r : Fin 102) (d : LocalDart) : Prop := (entry r 3).testBit (token d).val = true
def contacts (r : Fin 102) : Finset Contact :=
  Finset.univ.filter fun q => (entry r 4).testBit (contactOrder q).val = true

def changedColour (r : Fin 102) (included : Bool) (c : Color) : Color :=
  if included != complemented r then
    Color.swap (pair (moving r)).colors.1 (pair (moving r)).colors.2 c else c

def nextLocal (r : Fin 102) : Coloring patch where
  color d := changedColour r ((entry r 3).testBit (token d).val)
    ((profile (sourceProfile r)).color d)
  invariant _ := rfl

def nextWord (r : Fin 102) : Contact → Color :=
  fun q => changedColour r ((entry r 4).testBit (contactOrder q).val)
    (outsideWord (sourceProfile r) q)

def RegionConditions (r : Fin 102) : Prop :=
  (∀ d, selected r d → pairActiveDart (profile (sourceProfile r)) (pair (moving r)) d) ∧
  (∀ d : Interior, selected r (.inl (patch.alpha d)) ↔ selected r (.inl d)) ∧
  ∀ d e, pairActiveDart (profile (sourceProfile r)) (pair (moving r)) d →
    pairActiveDart (profile (sourceProfile r)) (pair (moving r)) e →
      patch.vert d = patch.vert e → (selected r d ↔ selected r e)

theorem local_region (r : Fin 102) (valid : RegionConditions r) :
    KempeRegion patch (profile (sourceProfile r)) (pair (moving r)) (selected r) :=
  ⟨valid.1,valid.2.1,valid.2.2⟩

def SeamConditions (r : Fin 102) : Prop :=
  ∀ j, selected r (.inr (.inr j)) ↔
    Sum.inl j ∈ contacts r ∧
      pairActiveColor (pair (moving r)) (outsideWord (sourceProfile r) (.inl j))

def ClosedContacts (r : Fin 102) : Prop :=
  ∀ p, p ∈ contacts r ↔ varContactMate (source r) p ∈ contacts r

def members (p : Fin 16) (j : Fin 3) : List Nat :=
  ((List.range 194).filter fun v => varEntry v 0 = 1 ∧ varProfile v = p ∧ varPair v = j)

private instance (m : Fin 9 → Fin 9) : Decidable (Compositional.CyclicBoundaryMatching.IsNoncrossingMatching m) := by
  unfold Compositional.CyclicBoundaryMatching.IsNoncrossingMatching Compositional.CyclicBoundaryMatching.ChordsCross
  infer_instance

def coversMatchings (r : Fin 102) : Bool :=
  (matchingCandidates (sourceProfile r) (moving r)).all fun m =>
    if decide (Compositional.CyclicBoundaryMatching.IsNoncrossingMatching m) then
      (members (sourceProfile r) (moving r)).any (fun v => decide (varMate v = m)) else true

def OneSource (r : Fin 102) : Prop :=
  source r < 194 ∧ varProfile (source r) = sourceProfile r
def TotalSource (r : Fin 102) : Prop := OneSource r ∧ varEntry (source r) 0 = 0
def PairSource (r : Fin 102) : Prop := OneSource r ∧ varEntry (source r) 0 = 1

def LinearRow (r : Fin 102) (lhs rhs : List Nat) : Prop :=
  L0BlueCountCertificate.rows[r.val]! = (lhs,rhs) ∨
    L0BlueCountCertificate.rows[r.val]! = (rhs,lhs)

def Partition (r : Fin 102) : Prop :=
  TotalSource r ∧ coversMatchings r = true ∧
    ((members (sourceProfile r) (moving r)).map varMate).Nodup ∧
    LinearRow r [source r] (members (sourceProfile r) (moving r))

def TargetCell (r : Fin 102) : Prop :=
  target r < 194 ∧ varEntry (target r) 0 = 1 ∧
  varProfile (target r) = targetProfile r ∧
  nextLocal r = profile (targetProfile r) ∧ nextWord r = outsideWord (targetProfile r) ∧
  varMate (target r) = varMate (source r) ∧
  varPair (target r) = if complemented r then relabelPair (moving r) (varPair (source r))
    else varPair (source r)

def Valid (r : Fin 102) : Prop :=
  if entry r 0 = 0 then Partition r
  else RegionConditions r ∧ SeamConditions r ∧
    if entry r 0 = 1 then
      TotalSource r ∧ contacts r = ∅ ∧ smallReady (observationWord (nextLocal r) (nextWord r)) ∧
        LinearRow r [source r] []
    else if entry r 0 = 2 then
      PairSource r ∧ contacts r = ∅ ∧ TargetCell r ∧ LinearRow r [source r] [target r]
    else if entry r 0 = 3 then
      PairSource r ∧ varPair (source r) = moving r ∧ ClosedContacts r ∧
        smallReady (observationWord (nextLocal r) (nextWord r)) ∧ LinearRow r [source r] []
    else
      entry r 0 = 4 ∧ PairSource r ∧ varPair (source r) = moving r ∧
        ClosedContacts r ∧ TargetCell r ∧ LinearRow r [source r] [target r]

private instance (r : Fin 102) : Decidable (RegionConditions r) := by
  unfold RegionConditions
  letI active (d : LocalDart) : Decidable
      (pairActiveDart (profile (sourceProfile r)) (pair (moving r)) d) := by
    unfold pairActiveDart pairActiveColor Color.twoColor
    infer_instance
  have : DecidablePred (fun d : LocalDart => ∀ e : LocalDart,
      pairActiveDart (profile (sourceProfile r)) (pair (moving r)) d →
      pairActiveDart (profile (sourceProfile r)) (pair (moving r)) e →
      patch.vert d = patch.vert e → (selected r d ↔ selected r e)) := fun _ => by
    unfold selected
    infer_instance
  unfold selected
  infer_instance

private instance (r : Fin 102) : Decidable (SeamConditions r) := by
  unfold SeamConditions selected pairActiveColor Color.twoColor
  infer_instance
private instance (r : Fin 102) : Decidable (ClosedContacts r) := by unfold ClosedContacts;infer_instance
private instance (r : Fin 102) : Decidable (OneSource r) := by unfold OneSource;infer_instance
private instance (r : Fin 102) : Decidable (TotalSource r) := by unfold TotalSource;infer_instance
private instance (r : Fin 102) : Decidable (PairSource r) := by unfold PairSource;infer_instance
private instance (r : Fin 102) (a b : List Nat) : Decidable (LinearRow r a b) := by unfold LinearRow;infer_instance
private instance (r : Fin 102) : Decidable (Partition r) := by unfold Partition;infer_instance
private instance (r : Fin 102) : Decidable (TargetCell r) := by unfold TargetCell;infer_instance
private instance (r : Fin 102) : Decidable (Valid r) := by unfold Valid;infer_instance

theorem rows_valid (r : Fin 102) : Valid r := by
  fin_cases r <;> decide +kernel

end Mettapedia.GraphTheory.FourColor.L0BlueCountRows
