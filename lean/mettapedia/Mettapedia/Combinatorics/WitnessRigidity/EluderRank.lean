import Mettapedia.Combinatorics.WitnessRigidity.EluderExact

/-!
# Disagreement masks and the last query of an incomparable transcript
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Eluder
open Finset Priced
open scoped Classical

noncomputable section

variable {Q : Type*} {P : (Q → Bool) → Prop} {x y : Q → Bool}
variable {S T : Finset Q} {q : Q} {m n d : ℕ}

variable {H : (Q → Bool) → Prop} {V : Finset Q} {z : Q → Bool}

def mask (x y : Q → Bool) := fun q => x q ^^ y q

@[simp] theorem mask_off : mask x y q = false ↔ x q = y q := by
  unfold mask
  cases x q <;> cases y q <;> decide

def ZeroOn (z : Q → Bool) (S : Finset Q) := ∀ q ∈ S, z q = false

/-- Order by inclusion of the sets of disagreements detected. -/
def Below (H : (Q → Bool) → Prop) (S T : Finset Q) :=
  ∀ z, H z → ZeroOn z T → ZeroOn z S

theorem Below.mono (h : S ⊆ T) : Below H S T :=
  fun _ _ ht q hq => ht q (h hq)

theorem Below.trans (h : Below H S T) (g : Below H T V) : Below H S V :=
  fun _ hz hv => h _ hz (g _ hz hv)

/-- This specializes to the binary eluder dimension with a pair of
oracles allowed at each step when H consists of all their differences. -/
def rank (H : (Q → Bool) → Prop) := dimension H (fun _ => false)

theorem Sequence.translate (h : Sequence P x S n)
    (hp : ∀ y, P y → H (mask x y)) : Sequence H (fun _ => false) S n := by
  induction n generalizing P H with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨i,hi,⟨y,hy,he⟩,h⟩ := h
    refine ⟨i,hi,⟨mask x y,hp y hy,fun hh => he (mask_off.mp hh).symm⟩,ih h ?_⟩
    exact fun y hy => ⟨hp y hy.1,mask_off.mpr hy.2.symm⟩

theorem Sequence.extra (h : Sequence H (fun _ => false) V n)
    (ht : V ⊆ S) (hz : H z) (hu : ZeroOn z V) (hne : ¬ZeroOn z S) :
    Sequence H (fun _ => false) S (n+1) := by
  induction n generalizing H with
  | zero =>
    unfold ZeroOn at hne
    push Not at hne
    obtain ⟨i,hi,he⟩ := hne
    exact ⟨i,hi,⟨z,hz,he⟩,True.intro⟩
  | succ n ih =>
    obtain ⟨i,hi,hy,h⟩ := h
    exact ⟨i,ht hi,hy,ih h ⟨hz,hu i hi⟩⟩

theorem advance (h : Sequence P x V n)
    (hp : ∀ y, P y → H (mask x y)) (ht : V ⊆ S) (hn : ¬Below H S V) :
    n+1 ≤ rank H S := by
  unfold Below at hn
  obtain ⟨z,hz⟩ := not_forall.mp hn
  obtain ⟨hh,hz⟩ := Classical.not_imp.mp hz
  obtain ⟨hu,he⟩ := Classical.not_imp.mp hz
  exact ((h.translate hp).extra ht hh hu he).le

theorem bounded (H : (Q → Bool) → Prop) (S : Finset Q) :
    rank H S ≤ S.card := dimension_le _ _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.Eluder
