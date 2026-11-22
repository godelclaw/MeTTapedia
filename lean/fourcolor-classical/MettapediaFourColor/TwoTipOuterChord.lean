import MettapediaFourColor.TwoTipOuterDisk
import MettapediaFourColor.DiskBoundaryShortChord

/-!
# Rigid closing edges have antipodal rim contacts

The two exceptions in the actual outer disk must occur one on each
chord arc. Its minimum and upper bounds exclude arcs of length two and
four. A rigid closing edge therefore joins antipodal ports, and its rim
contact pairs start five steps apart in the original wheel.
-/
namespace FourColor.TwoTipOuterChord

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EulerianSphere DiskBoundaryShortChord
open TwoTipHatChordSupply (boundary NoFour Rigid)
open TwoTipOuterIncidence (slot kIndex circuit tip extraAt)
open TwoTipOuterDisk (keep data cap cap_port cap_lower cap_ordinary cap_upper)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G) (noFour : NoFour N)
  (distinct : extraAt N 0 ≠ extraAt N (tip N))

abbrev diskRotation := (data N).toRotationSystem

local notation "D" => diskRotation N
local notation "P" => circuit N
local notation "S" => cap N noFour distinct

theorem simple : NativeSimpleCore.Simple D := by
  intro d e source target
  apply SimpleGraph.Dart.ext
  exact Prod.ext source target

def dart (a b : Fin 12) (edge : G.Adj (P a) (P b)) : (D).D :=
  ⟨((S).port a,(S).port b),edge⟩

private theorem return_eight : ∀ a : Fin 12, 8 + (a + 4) = a := by decide +kernel

set_option maxHeartbeats 400000 in
-- The alternatives concern only the two fixed extra slots in a twelve-cycle.
private theorem two_slots : ∀ k : Fin 5, ∀ a t : Fin 12, 0 < t.val → t.val < 8 →
    ∀ x y z : Bool, slot k (a + 1) = .inr x → slot k (a + 3) = .inr y →
      slot k (t + (a + 4)) = .inr z → False := by
  intro k a t start endArc x y z
  fin_cases k <;> revert a t start endArc x y z <;> decide +kernel

include noFour distinct in
private theorem avoid_four (a : Fin 12) (i j : Fin 10)
    (here : slot (kIndex N) a = .inl i) (there : slot (kIndex N) (a + 4) = .inl j)
    (edge : G.Adj (P a) (P (a + 4))) : False := by
  have back : G.Adj (P (a + 4)) (P ((⟨8,by decide⟩ : Fin 12) + (a + 4))) := by
    change G.Adj (P (a + 4)) (P (8 + (a + 4)))
    rw [return_eight]
    exact edge.symm
  obtain ⟨t,positive,within,z,atZ⟩ := TwoTipOuterDisk.chord_extra N noFour distinct
    (a + 4) 8 (by decide) (by decide) j i there
    (by change slot (kIndex N) (8 + (a + 4)) = .inl i; rwa [return_eight]) back
  have one : degree D ((S).port (a + 1)) ≤ 4 ∨ degree D ((S).port (a + 3)) ≤ 4 := by
    cases atX : slot (kIndex N) (a + 1) with
    | inl h => exact Or.inl (cap_ordinary N noFour distinct _ h atX)
    | inr x =>
      cases atY : slot (kIndex N) (a + 3) with
      | inl h => exact Or.inr (cap_ordinary N noFour distinct _ h atY)
      | inr y => exact (two_slots (kIndex N) a t positive within x y z atX atY atZ).elim
  exact DiskBoundaryShortChord.avoid_four D S (simple N) (cap_lower N noFour distinct)
    a (dart N noFour distinct a (a + 4) edge) rfl rfl
    (cap_ordinary N noFour distinct a i here) (cap_ordinary N noFour distinct _ j there)
    (cap_upper N noFour distinct) one (TwoTipOuterDisk.interior_minimum N noFour distinct)

theorem rigid_position : ∀ k : Fin 5, ∀ a : Fin 12, ∀ i : Fin 10,
    slot k a = .inl i → Rigid k.val i → a.val % 2 = 1 := by
  unfold Rigid
  decide +kernel

private theorem even_spread : ∀ a b : Fin 12, a.val % 2 = 1 → b.val % 2 = 1 → a ≠ b →
    b = a + 2 ∨ b = a + 4 ∨ b = a + 6 ∨ a = b + 4 ∨ a = b + 2 := by decide +kernel

include noFour distinct in
theorem length (a b : Fin 12) (i j : Fin 10)
    (here : slot (kIndex N) a = .inl i) (there : slot (kIndex N) b = .inl j)
    (rigidI : Rigid N.k i) (rigidJ : Rigid N.k j) (edge : G.Adj (P a) (P b)) :
    b = a + 6 := by
  have first := rigid_position (kIndex N) a i here rigidI
  have second := rigid_position (kIndex N) b j there rigidJ
  have different : a ≠ b := fun same => edge.ne (congrArg P same)
  have avoidTwo (x : Fin 12) (p q : Fin 10) (atX : slot (kIndex N) x = .inl p)
      (atY : slot (kIndex N) (x + 2) = .inl q) (link : G.Adj (P x) (P (x + 2))) : False :=
    DiskBoundaryShortChord.avoid_two D S (simple N) (cap_lower N noFour distinct) x
      (dart N noFour distinct x (x + 2) link) rfl rfl
      (cap_ordinary N noFour distinct _ p atX) (cap_ordinary N noFour distinct _ q atY)
  rcases even_spread a b first second different with eq | eq | eq | eq | eq
  · subst b
    exact (avoidTwo a i j here there edge).elim
  · subst b
    exact (avoid_four N noFour distinct a i j here there edge).elim
  · exact eq
  · subst a
    exact (avoid_four N noFour distinct b j i there here edge.symm).elim
  · subst a
    exact (avoidTwo b j i there here edge.symm).elim

private def rightOffset (k : Fin 5) (a : Fin 12) : Bool :=
  match slot k a, slot k (a + 6) with
  | .inl i, .inl j => j == i + 5
  | _, _ => true

private theorem half_rim : ∀ k : Fin 5, ∀ a t u : Fin 12,
    0 < t.val → t.val < 6 → 0 < u.val → u.val < 6 →
    ∀ z w, slot k (t + a) = .inr z → slot k (u + (a + 6)) = .inr w →
      rightOffset k a = true := by decide +kernel

include noFour distinct in
theorem antipodal (a b : Fin 12) (i j : Fin 10)
    (here : slot (kIndex N) a = .inl i) (there : slot (kIndex N) b = .inl j)
    (rigidI : Rigid N.k i) (rigidJ : Rigid N.k j) (edge : G.Adj (P a) (P b)) :
    b = a + 6 ∧ j = i + 5 := by
  have half := length N noFour distinct a b i j here there rigidI rigidJ edge
  subst b
  have comm : ∀ a : Fin 12, 6 + a = a + 6 := fun a => add_comm 6 a
  obtain ⟨t,positive,within,z,extra⟩ :=
    TwoTipOuterDisk.chord_extra N noFour distinct a 6 (by decide) (by decide) i j
      here (by change slot (kIndex N) (6 + a) = .inl j; rwa [comm])
      (by change G.Adj (P a) (P (6 + a)); rwa [comm])
  have returned : 6 + (a + 6) = a :=
    (by decide +kernel : ∀ a : Fin 12, 6 + (a + 6) = a) a
  obtain ⟨u,otherPositive,otherWithin,w,otherExtra⟩ :=
    TwoTipOuterDisk.chord_extra N noFour distinct (a + 6) 6 (by decide) (by decide) j i
      there (by change slot (kIndex N) (6 + (a + 6)) = .inl i; rwa [returned])
      (by change G.Adj (P (a + 6)) (P (6 + (a + 6))); rw [returned]; exact edge.symm)
  have read := half_rim (kIndex N) a t u positive within otherPositive otherWithin z w
    extra otherExtra
  exact ⟨rfl,by simpa only [rightOffset,here,there,beq_iff_eq] using read⟩

end
end FourColor.TwoTipOuterChord
