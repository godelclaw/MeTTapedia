import Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
open L0WiredCapFinite
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def allFin {n : Nat} (p : Fin n → Bool) : Bool := (List.finRange n).all p
def anyFin {n : Nat} (p : Fin n → Bool) : Bool := (List.finRange n).any p

theorem allFin_true {n : Nat} (p : Fin n → Bool) : allFin p = true ↔ ∀ i, p i = true := by
  simp [allFin]
theorem anyFin_true {n : Nat} (p : Fin n → Bool) : anyFin p = true ↔ ∃ i, p i = true := by
  simp [anyFin]

theorem bool_eq_true_iff (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> decide

def activeBool (p : Fin 3) (a : Col) : Bool :=
  (a == (pairColours p).1) || (a == (pairColours p).2)

theorem activeBool_true (p : Fin 3) (a : Col) : activeBool p a = true ↔ active p a := by
  simp [activeBool,active]

def activeMateBool (s : Profile) (m : Fin 7 → Fin 7) : Bool :=
  allFin fun p => (m p != p) == activeBool (movePair s) (observation s ⟨14+p.val,by omega⟩)

theorem activeMateBool_true (s : Profile) (m : Fin 7 → Fin 7) :
    activeMateBool s m = true ↔ ActiveMate s m := by
  simp only [activeMateBool,allFin_true,bool_eq_true_iff,activeBool_true,ActiveMate]
  simp

def closedBool (s : Profile) (m : Fin 7 → Fin 7) (j : Fin 5) : Bool :=
  allFin fun p => selection s j ⟨14+p.val,by omega⟩ == selection s j ⟨14+(m p).val,by omega⟩

theorem closedBool_true (s : Profile) (m : Fin 7 → Fin 7) (j : Fin 5) :
    closedBool s m j = true ↔ PortClosed s m j := by
  simp [closedBool,allFin_true,PortClosed]

def matchingCheck (s : Profile) (i : Fin 51) : Bool :=
  let m := restored (inactivePort s) (sixMate i)
  if (height s == 0) || !activeMateBool s m then true
  else anyFin (closedBool s m)

private theorem matching_checked : allFin (fun s : Profile =>
    allFin (fun i : Fin 51 => matchingCheck s i)) = true := by
  decide +kernel

theorem matching_supplies_move (s : Profile) (i : Fin 51)
    (nonterminal : height s ≠ 0)
    (active : ActiveMate s (restored (inactivePort s) (sixMate i))) :
    ∃ j : Fin 5, PortClosed s (restored (inactivePort s) (sixMate i)) j := by
  have checked := (allFin_true _).mp ((allFin_true _).mp matching_checked s) i
  have activeB := (activeMateBool_true _ _).mpr active
  have choices : anyFin (closedBool s (restored (inactivePort s) (sixMate i))) = true := by
    simpa [matchingCheck,nonterminal,activeB] using checked
  obtain ⟨j,hj⟩ := (anyFin_true _).mp choices
  exact ⟨j,(closedBool_true _ _ _).mp hj⟩

end Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
