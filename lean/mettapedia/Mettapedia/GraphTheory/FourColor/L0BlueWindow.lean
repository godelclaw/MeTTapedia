import Mettapedia.GraphTheory.FourColor.L0BlueCountCertificate
import Mettapedia.GraphTheory.FourColor.L0RimCoclosure
import Mettapedia.GraphTheory.FourColor.PortTangleKempeSewnCount
import Mettapedia.GraphTheory.FourColor.Compositional.BoundaryMatchingEnumeration
import Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching

/-! # The retained nine-vertex patch in the blue closing window

The first nine observations colour interior edges, the next six colour
the seam, and the final three colour the retained native ports. An
exterior contributes three further native ports. These are complete
local cubic stars, rather than independent boundary possibilities.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueWindow

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
open FullereneL0ColourContract

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev Interior := Fin 9 × Bool
abbrev Contact := Fin 6 ⊕ Fin 3
abbrev LocalPort := Fin 3 ⊕ Fin 6
abbrev LocalDart := Interior ⊕ LocalPort

def starts : Fin 9 → Fin 9 := ![0,0,1,2,3,4,5,1,7]
def ends : Fin 9 → Fin 9 := ![6,3,2,3,4,5,6,7,8]
def seamOwner : Fin 6 → Fin 9 := ![6,5,4,2,7,8]
def nativeOwner : Fin 3 → Fin 9 := ![1,8,0]

def patch : PortTangle (Fin 9) Interior LocalPort where
  vert
    | .inl (e,false) => starts e
    | .inl (e,true) => ends e
    | .inr (.inl p) => nativeOwner p
    | .inr (.inr q) => seamOwner q
  alpha d := (d.1,!d.2)
  alpha_involutive := by rintro ⟨e,b⟩;cases b <;> rfl
  alpha_fixfree := by rintro ⟨e,b⟩;cases b <;> simp
  no_self_loops := by decide +kernel

def token : LocalDart → Fin 18
  | .inl (e,_) => e.castLE (by decide)
  | .inr (.inl p) => ⟨15+p.val,by omega⟩
  | .inr (.inr q) => ⟨9+q.val,by omega⟩

def palette (n : Nat) : Color := if n=1 then red else if n=2 then blue else purple
def pair : Fin 3 → TaitColorPair := ![.redBlue,.redPurple,.bluePurple]

private instance (p : TaitColorPair) (c : Color) : Decidable (pairActiveColor p c) := by
  unfold pairActiveColor Color.twoColor
  infer_instance

def profileColour (p : Fin 16) (t : Fin 18) : Color :=
  palette ((L0BlueCountCertificate.profileData[p.val]! / 4^t.val) % 4)

def profile (p : Fin 16) : Coloring patch where
  color d := profileColour p (token d)
  invariant _ := rfl

private instance (c : Coloring patch) : Decidable (IsProper c) := by
  unfold IsProper
  have : DecidablePred (fun d : LocalDart => ∀ e : LocalDart,
      patch.vert d = patch.vert e → d ≠ e → c.color d ≠ c.color e) := fun _ => inferInstance
  infer_instance

def contactOrder : Contact ≃ Fin 9 := finSumFinEquiv

def outsideWord (p : Fin 16) : Contact → Color :=
  fun q => palette ((L0BlueCountCertificate.profileData[p.val]! / 4^(18+(contactOrder q).val)) % 4)

def nativeOrder : Fin 6 ≃ Fin 3 ⊕ Fin 3 where
  toFun p := ![.inl 0,.inl 1,.inr 0,.inr 1,.inr 2,.inl 2] p
  invFun
    | .inl p => ![0,1,5] p
    | .inr p => ![2,3,4] p
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def observationWord (localField : Coloring patch) (q : Contact → Color) : Word :=
  ![localField.color (.inr (.inl 0)),localField.color (.inr (.inl 1)),
    q (.inr 0),q (.inr 1),q (.inr 2),localField.color (.inr (.inl 2))]

def smallReady (w : Word) : Prop :=
  (∃ s z : Color, NewExtension w (seedEdges w s z)) ∨
    ∃ p reversed kind, w = L0RimCoclosure.patternWord p reversed kind

instance (w : Word) : Decidable (smallReady w) := by unfold smallReady;infer_instance

theorem smallReady_iff (w : Word) : smallReady w ↔ L0RimCoclosure.Ready w := by
  constructor
  · rintro (⟨s,z,h⟩ | h)
    · exact .inl ⟨seedEdges w s z,h⟩
    · exact .inr h
  · rintro (⟨x,h⟩ | h)
    · exact .inl ⟨x 7,x 8,by simpa only [← extension_seed h] using h⟩
    · exact .inr h

theorem patch_cubic : IsCubic patch := by unfold IsCubic;decide +kernel
theorem profiles_proper : ∀ p, IsProper (profile p) := by decide +kernel
theorem seam_values : ∀ p j, (profile p).color (.inr (.inr j)) = outsideWord p (.inl j) := by decide +kernel

def varEntry (v : Nat) (field : Nat) : Nat :=
  let code := L0BlueCountCertificate.variableData[v]!
  match field with
  | 0 => code % 2
  | 1 => (code / 2) % 16
  | 2 => (code / 32) % 4
  | _ => code / 128
def varProfile (v : Nat) : Fin 16 := Fin.ofNat 16 (varEntry v 1)
def varPair (v : Nat) : Fin 3 := Fin.ofNat 3 (varEntry v 2)
def varMate (v : Nat) : Fin 9 → Fin 9 := fun p => Fin.ofNat 9 (varEntry v 3 / 9^p.val)
def varContactMate (v : Nat) : Contact → Contact :=
  fun p => contactOrder.symm (varMate v (contactOrder p))

def relabelPair (moving observer : Fin 3) : Fin 3 :=
  if moving=observer then observer else
    if moving=0 then (if observer=1 then 2 else 1)
    else if moving=1 then (if observer=0 then 2 else 0)
    else if observer=0 then 1 else 0

theorem relabelPair_active : ∀ moving observer c,
    pairActiveColor (pair (relabelPair moving observer))
      (Color.swap (pair moving).colors.1 (pair moving).colors.2 c) ↔
        pairActiveColor (pair observer) c := by decide +kernel

def activeContacts (p : Fin 16) (j : Fin 3) : Finset (Fin 9) :=
  Finset.univ.filter fun q => pairActiveColor (pair j) (outsideWord p (contactOrder.symm q))

def matchingCandidates (p : Fin 16) (j : Fin 3) : List (Fin 9 → Fin 9) :=
  Compositional.BoundaryMatchingEnumeration.enumerate 9
    ((List.finRange 9).filter fun q => q ∈ activeContacts p j)

end Mettapedia.GraphTheory.FourColor.L0BlueWindow
