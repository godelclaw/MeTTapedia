import Mettapedia.Combinatorics.WitnessRigidity.BlockChoicePositive

/-!
# Cost of a short list on promised inputs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {I W O : Type*} [Fintype I] [DecidableEq I] {f : (I → Bool) → Bool}
/-- A list may have false names, or even be empty on negative inputs. -/
def Returns (V : (I → Bool) → W → Prop) (f : (I → Bool) → Bool)
    (q : Strategy I (List W)) :=
  ∀ x, f x = true → ∃ w ∈ answer q x, V x w

def Checks (V : (I → Bool) → W → Prop) (p : W → Strategy I Bool) (r : ℕ) :=
  ∀ x w, (answer (p w) x = true ↔ V x w) ∧ paid (p w) x ≤ r

def anyCheck (p : W → Strategy I Bool) : List W → Strategy I Bool
  | [] => .stop false
  | w :: l => (p w).bind (fun b => if b then .stop true else anyCheck p l)

variable {V : (I → Bool) → W → Prop} {p : W → Strategy I Bool} {r : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem any_spec (hc : Checks V p r) (l : List W) (x : I → Bool) :
    (answer (anyCheck p l) x = true ↔ ∃ w ∈ l, V x w) ∧
    paid (anyCheck p l) x ≤ l.length * r := by
  induction l with
  | nil => simp [answer,paid,anyCheck,run]
  | cons w l ih =>
    obtain ⟨he,hb⟩ := hc x w
    simp only [answer,paid,anyCheck,run_bind,List.length_cons,add_mul,one_mul,List.length_append] at he hb ih ⊢
    rw [show (∃ a ∈ w :: l, V x a) ↔ V x w ∨ ∃ a ∈ l, V x a by simp [List.mem_cons,or_and_right,exists_or], ← he]
    cases hw : (run x (p w)).2 <;> simp [run,ih.1] <;> omega

theorem list_lower (hf : Full f) (hs : ∀ x w, V x w → f x = true)
    (hc : Checks V p r) (q : Strategy I (List W)) (hq : Returns V f q) :
    ∃ x, f x = true ∧ Fintype.card I ≤ (run x q).1.toFinset.card + (answer q x).length * r := by
  have he (x) : (run x (q.bind (anyCheck p))).2 = f x := by
    rw [run_bind]
    apply Bool.eq_iff_iff.mpr
    change answer (anyCheck p (answer q x)) x = true ↔ _
    rw [(any_spec hc ..).1]
    exact ⟨fun ⟨w,_,hw⟩ => hs x w hw,hq x⟩
  obtain ⟨x,hx,hu⟩ := positive hf _ id he
  let a := (run x q).1
  let b := (run x (anyCheck p (answer q x))).1
  have hh : univ ⊆ a.toFinset ∪ b.toFinset := fun i _ => by
    simpa [a,b,answer,run_bind] using hu i
  rw [← card_univ]
  exact ⟨x,hx,(card_le_card hh).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (b.toFinset_card_le.trans (any_spec hc _ x).2) _))⟩

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
