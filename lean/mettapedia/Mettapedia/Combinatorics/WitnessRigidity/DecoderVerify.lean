import Mettapedia.Combinatorics.WitnessRigidity.DecoderBook

/-!
# Kernel verification of the small decoder catalogue

For each active orbit of density three eighths, test the full orbit
and every possible position of a fixed sign. A conference section
uses one additional independent input sign.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Spin.Packed

def extra (n t j : ℕ) : ℕ := if j < n ∧ t = conference then 1 else 0
def arity (n t j : ℕ) := n + extra n t j
def budget (n t j : ℕ) := arity n t j - (if j < n then 2 else 1)

def checkPackets (n t : ℕ) : Bool :=
  if (eval n t axis).score = 96 then
    decide (4 ≤ n) && (decide (t ≠ conference) || decide (n = 6)) &&
      (List.range (n+1)).all fun j =>
        (packet t j).verifies n t j (arity n t j) (budget n t j)
  else true

set_option maxHeartbeats 6000000 in
theorem verified {n t j : ℕ} (size : n ≤ 6) (key : t ∈ catalogue n)
    (score : (eval n t axis).score = 96) (pin : j ≤ n) :
    4 ≤ n ∧ (t = conference → n = 6) ∧
    (packet t j).verifies n t j (arity n t j) (budget n t j) = true := by
  have check : ∀ i : Fin 7, (catalogue i.val).all (checkPackets i.val) = true := by
    decide +kernel
  have b : checkPackets n t = true := List.all_eq_true.mp (check ⟨n,by omega⟩) t key
  simp only [checkPackets,score,ite_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at b
  exact ⟨b.1.1,fun e => b.1.2.resolve_left (not_not.mpr e),
    List.all_eq_true.mp b.2 j (List.mem_range.mpr (by omega))⟩

end Mettapedia.Combinatorics.WitnessRigidity.Spin.Packed
