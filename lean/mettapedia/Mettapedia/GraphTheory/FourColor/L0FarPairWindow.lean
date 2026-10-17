import Mettapedia.GraphTheory.FourColor.PortTangleKempeLocalCount
import Mettapedia.GraphTheory.FourColor.Compositional.BoundaryMatchingEnumeration
import Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching
import Mettapedia.GraphTheory.FourColor.L0RimCoclosure

/-! # A two-phase plan for the opposite placement in a pentagon pair

Removing the middle perimeter vertex of the marked two-pentagon cap leaves
seven actual vertices. Five purple contacts join an arbitrary exterior;
two retained native ports lie on the local piece. One observed red/purple
matching chooses either a direct sewn exchange or a local red/blue exchange
followed by a sewn exchange using that same outside matching.
-/
namespace Mettapedia.GraphTheory.FourColor.L0FarPairWindow

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
open FullereneL0ColourContract
open Compositional.CyclicBoundaryMatching

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Interior := Fin 7 × Bool
abbrev LocalPort := Fin 2 ⊕ Fin 5
abbrev Contact := Fin 5 ⊕ Fin 4
abbrev LocalDart := Interior ⊕ LocalPort

def starts : Fin 7 → Fin 7 := ![0,0,1,2,2,3,3]
def ends : Fin 7 → Fin 7 := ![1,4,2,3,6,4,5]
def seamOwner : Fin 5 → Fin 7 := ![6,1,0,4,5]
def nativeOwner : Fin 2 → Fin 7 := ![5,6]

def patch : PortTangle (Fin 7) Interior LocalPort where
  vert
    | .inl (e,false) => starts e
    | .inl (e,true) => ends e
    | .inr (.inl p) => nativeOwner p
    | .inr (.inr q) => seamOwner q
  alpha d := (d.1,!d.2)
  alpha_involutive := by rintro ⟨e,b⟩;cases b <;> rfl
  alpha_fixfree := by rintro ⟨e,b⟩;cases b <;> simp
  no_self_loops := by decide +kernel

def token : LocalDart → Fin 14
  | .inl (e,_) => e.castLE (by decide)
  | .inr (.inr q) => ⟨7+q.val,by omega⟩
  | .inr (.inl p) => ⟨12+p.val,by omega⟩

def initialValue : Fin 14 → Color := ![blue,red,red,purple,blue,blue,red,purple,purple,purple,purple,purple,blue,red]

def profile (prepared : Bool) : Coloring patch where
  color d := if prepared then Color.swap red blue (initialValue (token d)) else initialValue (token d)
  invariant _ := rfl

def outsideWord : Contact → Color
  | .inl _ => purple
  | .inr p => ![purple,purple,blue,red] p

def contactOrder : Contact ≃ Fin 9 := finSumFinEquiv

def nativeOrder : Fin 6 ≃ Fin 2 ⊕ Fin 4 where
  toFun p := ![.inl 0,.inr 0,.inr 1,.inr 2,.inr 3,.inl 1] p
  invFun
    | .inl p => ![0,5] p
    | .inr p => ![1,2,3,4] p
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def observationWord (l : Coloring patch) (q : Contact → Color) : Word :=
  ![l.color (.inr (.inl 0)),q (.inr 0),q (.inr 1),q (.inr 2),q (.inr 3),l.color (.inr (.inl 1))]

private instance (c : Coloring patch) : Decidable (IsProper c) := by
  unfold IsProper
  infer_instance

theorem patch_cubic : IsCubic patch := by unfold IsCubic;decide +kernel
theorem profiles_proper : ∀ b, IsProper (profile b) := by decide +kernel

theorem preparation_eq :
    switchRegion patch (profile false) .redBlue
      (pairActiveDart (profile false) .redBlue) (globalRegion patch (profile false) .redBlue) = profile true := by
  change globalSwitch patch (profile false) .redBlue = _
  apply Coloring.ext'
  funext d
  exact globalSwitch_color patch (profile false) .redBlue d

theorem preparation_no_seam : ∀ q : Fin 5,
    ¬pairActiveDart (profile false) .redBlue (.inr (.inr q)) := by
  unfold pairActiveDart pairActiveColor Color.twoColor
  decide +kernel

def mateData : Array Nat := #[296283340,208733356,296153740,122608972,121442572,296281740,208731756,296035340,296020940,36514988,35348588,36500588,34282988,34153388]
def preparationData : Array Bool := #[true,false,true,false,true,true,false,true,true,false,false,false,false,false]
def localMasks : Array Nat := #[6144,0,8121,0,6144,6144,0,7352,8121,0,3918,0,2380,3918]
def contactMasks : Array Nat := #[48,96,63,96,48,48,96,57,63,96,126,96,114,126]

def mate (i : Fin 14) (p : Fin 9) : Fin 9 :=
  Fin.ofNat 9 (mateData[i.val]! / 9^p.val)
def contactMate (i : Fin 14) : Contact → Contact :=
  fun p => contactOrder.symm (mate i (contactOrder p))
def prepare (i : Fin 14) : Bool := preparationData[i.val]!
def selected (i : Fin 14) (d : LocalDart) : Prop := (localMasks[i.val]!).testBit (token d).val = true
instance (i : Fin 14) : DecidablePred (selected i) := fun _ => inferInstanceAs (Decidable (_ = true))
def contacts (i : Fin 14) : Finset Contact :=
  Finset.univ.filter fun q => (contactMasks[i.val]!).testBit (contactOrder q).val = true

def RegionConditions (i : Fin 14) : Prop :=
  (∀ d, selected i d → pairActiveDart (profile (prepare i)) .redPurple d) ∧
  (∀ d : Interior, selected i (.inl (patch.alpha d)) ↔ selected i (.inl d)) ∧
  ∀ d e, pairActiveDart (profile (prepare i)) .redPurple d →
    pairActiveDart (profile (prepare i)) .redPurple e → patch.vert d = patch.vert e →
    (selected i d ↔ selected i e)

private instance (i : Fin 14) : Decidable (RegionConditions i) := by
  unfold RegionConditions
  letI active (d : LocalDart) : Decidable
      (pairActiveDart (profile (prepare i)) .redPurple d) := by
    unfold pairActiveDart pairActiveColor Color.twoColor
    infer_instance
  have : DecidablePred (fun d : LocalDart => ∀ e : LocalDart,
      pairActiveDart (profile (prepare i)) .redPurple d →
      pairActiveDart (profile (prepare i)) .redPurple e →
      patch.vert d = patch.vert e → (selected i d ↔ selected i e)) := fun _ => by
    unfold selected
    infer_instance
  unfold selected
  infer_instance

theorem region_conditions : ∀ i, RegionConditions i := by decide +kernel

theorem local_region (i : Fin 14) :
    KempeRegion patch (profile (prepare i)) .redPurple (selected i) :=
  ⟨(region_conditions i).1,(region_conditions i).2.1,(region_conditions i).2.2⟩

theorem mate_closed : ∀ i p, p ∈ contacts i ↔ contactMate i p ∈ contacts i := by
  decide +kernel

theorem seam : ∀ i q, selected i (.inr (.inr q)) ↔
    Sum.inl q ∈ contacts i ∧ pairActiveColor .redPurple (outsideWord (.inl q)) := by
  unfold selected contacts pairActiveColor Color.twoColor
  decide +kernel

noncomputable def nextLocal (i : Fin 14) : Coloring patch :=
  switchRegion patch (profile (prepare i)) .redPurple (selected i) (local_region i)
def nextWord (i : Fin 14) : Contact → Color :=
  PortTangleKempeSewnCount.nextWord .redPurple outsideWord (contacts i)

def directRim : Fin 9 → Color := ![red,purple,blue,purple,red,purple,blue,purple,blue]
def preparedRim : Fin 9 → Color := ![blue,purple,blue,red,purple,blue,purple,red,red]

def completion (i : Fin 14) : Fin 9 → Color := if prepare i then preparedRim else directRim

theorem literal_extension : ∀ i,
    NewExtension (observationWord (nextLocal i) (nextWord i)) (completion i) := by
  decide +kernel

def activeList : List (Fin 9) := [0,1,2,3,4,5,6,8]
def candidates : List (Fin 9 → Fin 9) :=
  Compositional.BoundaryMatchingEnumeration.enumerate 9 activeList

private instance (m : Fin 9 → Fin 9) : Decidable (Compositional.CyclicBoundaryMatching.IsNoncrossingMatching m) := by
  unfold Compositional.CyclicBoundaryMatching.IsNoncrossingMatching Compositional.CyclicBoundaryMatching.ChordsCross
  infer_instance

def covers : Bool := candidates.all fun m =>
  if decide (Compositional.CyclicBoundaryMatching.IsNoncrossingMatching m) then
    (List.finRange 14).any fun i => decide (mate i = m) else true

theorem covers_checked : covers = true := by decide +kernel

theorem active_iff : ∀ p : Fin 9,
    pairActiveColor .redPurple (outsideWord (contactOrder.symm p)) ↔ p ∈ activeList.toFinset := by
  unfold pairActiveColor Color.twoColor
  decide +kernel

end Mettapedia.GraphTheory.FourColor.L0FarPairWindow
