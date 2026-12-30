import Mettapedia.Combinatorics.WitnessRigidity.FiberLiftEncoded

/-!
# Branching on independent layouts of the same instance
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication PrefixFormula PrefixFormula.Scale ProbeProjection.Rows SkipHosts
open scoped Classical

noncomputable section

variable {v r a b B : ℕ}

def Many (v r B a : ℕ) :=
  ∀ (A K : Type) [Fintype A] (V Q : A → Type)
    [∀ j, AddCommGroup (V j)] [∀ j, Fintype (Q j)], Fintype.card A ≤ 2^a →
    ∀ (e : Names v r) (F : A → K → Column (Labels v) r)
      (p : A → Wiring (Physical v r) (Fin B)) (w : ∀ j, Fin B → V j)
      (s : ∀ j, V j) (M : ∀ j, Machine (Fin B) (Q j)) (out : ∀ j, Q j → K)
      (pay : A → List (Fin B) → Prop),
      (∀ j, Light (w j) a) →
      Encoded p w s M out (dom e (symbols v r)) (sat e (symbols v r)) F pay →
      (∀ j l, pay j l → cost (p j) l ≤ v/95) →
      ∃ j, 2^a < Fintype.card (Q j)

/-- Each program can have a different arrangement of constants, copies
and complements. The charged set is determined on its own halting run. -/
theorem Lower.many (h : Lower v r b) (ha : a ≤ b) (i : Physical v r) :
    Many v r B a := by
  intro A K _ V Q _ _ hA e F p w s M out pay hw hs hp
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  obtain ⟨j,hj⟩ := h A K V Q (hA.trans he) e F _ _ _ _
    (fun j => light (p j) (increase (hw j) ha)) (hs.transport i hp)
  exact ⟨j,he.trans_lt hj⟩

/-- A common physical retest bound and a bound on the number of logical
sites with copies are sufficient. No bound on multiplicities is needed. -/
theorem Many.copies (h : Many v r B a) (ha : 2*a ≤ v/95)
    {A K : Type} [Fintype A] {Q : A → Type} [∀ j, Fintype (Q j)]
    (hA : Fintype.card A ≤ 2^a) (e : Names v r) (F : A → K → Column (Labels v) r)
    (p : A → Wiring (Physical v r) (Fin B)) (w : A → Fin B → Fin a → ZMod 2)
    (s : A → Fin a → ZMod 2) (M : ∀ j, Machine (Fin B) (Q j)) (out : ∀ j, Q j → K)
    (hp : ∀ j, (aliases (p j) univ).card ≤ a)
    (hs : Encoded p w s M out (dom e (symbols v r)) (sat e (symbols v r)) F
      (fun _ l => (reused l).card ≤ a)) :
    ∃ j, 2^a < Fintype.card (Q j) := by
  apply h A K (fun _ => Fin a → ZMod 2) Q hA e F p w s M out _
    (fun j => Light.bits (w j)) hs
  intro j l hl
  have ht := hp j
  exact (cost_bound a (p j) l hl).trans ((min_le_right _ _).trans (by omega))

def OneRecord (v r B a : ℕ) :=
  ∀ (Q K : Type) [Fintype Q] (e : Names v r) (F : K → Column (Labels v) r)
    (p : Wiring (Physical v r) (Fin B)) (M : Machine (Fin B) Q) (out : Q → K),
    (aliases p univ).card ≤ a → OnRecord e p F M out a → 2^a < Fintype.card Q

theorem Direct.one (h : Direct v r b) (ha : a ≤ b) (ht : 2*a ≤ v/95) :
    OneRecord v r B a := by
  intro Q K _ e F p M out hp hs
  exact (Nat.pow_le_pow_right (by decide) ha).trans_lt (h.record e p F M out hs (by omega))

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
