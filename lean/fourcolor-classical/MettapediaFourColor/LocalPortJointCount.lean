import MettapediaFourColor.LocalPortWindows

/-!
# Multiplicities for joint choices of five-site fillings

Each coordinate step injects a fibre of the assignment into
the next one. After a full cycle the inequalities return to the
starting count. Change one coordinate at a time.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Ten
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {s : Ten.Site → Fin k}
  {i j l : Ten.Site} {w v : Word 5} {t : Ten.Phase} {e : Ten.Palette}

namespace PlanarCuts
open Pentagon
variable {J : Type} {S : J → Ten.Site → Fin k}

namespace Windows
variable [Fintype W] {r : W → Ink} {E : J → Ten.Palette}
  {c d : J → Ten.Phase} (b : Windows H p z S)

def group (H : SimpleGraph W) (p : W → Ink) (z : Fin k → W) (S : J → Ten.Site → Fin k)
    (r : W → Ink) (E : J → Ten.Palette) (c : J → Ten.Phase) :=
  Finset.univ.filter fun q => Vertex.Route H p q ∧ Fixed z S r q ∧
    ∀ i, q ∘ z ∘ S i = Ten.paint (E i) (c i)

omit [NeZero k] in
theorem member : q ∈ group H p z S r E c ↔ Vertex.Route H p q ∧ Fixed z S r q ∧
    ∀ i, q ∘ z ∘ S i = Ten.paint (E i) (c i) := by
  simp only [group,Finset.mem_filter,Finset.mem_univ,true_and]

include b

theorem single (i : J) (next : d i = c i + 1) (same : ∀ j, i ≠ j → d j = c j) :
    (group H p z S r E c).card ≤ (group H p z S r E d).card := by
  refine Finset.card_le_card_of_injOn (tick H z (S i) (E i) (c i)) ?_ ?_
  · intro x hx
    obtain ⟨path,fixed,showing⟩ := member.mp hx
    obtain ⟨step,now,keep⟩ := (b.disk i).advance path (showing i)
    refine member.mpr ⟨path.tail step,fixed.trans (fun u f => keep u (f i)),fun j => ?_⟩
    by_cases h : i = j
    · subst j
      rwa [next]
    rw [same _ h,← showing j]
    exact funext fun u => keep _ (b.separate i j h u)
  intro x hx y hy eq
  have ok := (b.disk i).ok
  have h := congrArg (tick H z (S i) (E i) (c i)) eq
  rwa [tick_twice (Vertex.route_proper ok (member.mp hx).1),
    tick_twice (Vertex.route_proper ok (member.mp hy).1)] at h

open Fin.NatCast

theorem one (i : J) (same : ∀ j, i ≠ j → d j = c j) :
    (group H p z S r E c).card ≤ (group H p z S r E d).card := by
  let f (n : ℕ) (j : J) := if i = j then c i + n else c j
  have many (n : ℕ) : (group H p z S r E c).card ≤ (group H p z S r E (f n)).card := by
    induction n with
    | zero =>
      have u : f 0 = c := by funext j; by_cases h : i = j <;> simp [f,h]
      rw [u]
    | succ n ih =>
      refine ih.trans (b.single i ?_ ?_)
      · simp [f,add_assoc]
      intro j h
      simp [f,h]
  have target : f (d i - c i).val = d := by
    funext j
    by_cases h : i = j
    · subst j
      simp [f]
    simp [f,h,same _ h]
  rw [← target]
  exact many _

theorem all_le [Finite J] (c d : J → Ten.Phase) :
    (group H p z S r E c).card ≤ (group H p z S r E d).card := by
  let _ := Fintype.ofFinite J
  let f (T : Finset J) (i : J) := if i ∈ T then d i else c i
  have many (T : Finset J) : (group H p z S r E c).card ≤ (group H p z S r E (f T)).card := by
    induction T using Finset.induction_on with
    | empty => simp [f]
    | @insert i T _ ih =>
      exact ih.trans (b.one i (fun j h => by simp [f,h.symm]))
  have target : f Finset.univ = d := by ext; simp [f]
  rw [← target]
  exact many _

theorem uniform [Finite J] (c d : J → Ten.Phase) :
    (group H p z S r E c).card = (group H p z S r E d).card :=
  le_antisymm (b.all_le c d) (b.all_le d c)

end Windows
end PlanarCuts


end
end FourColor.Augment.Local.Port.Dual
