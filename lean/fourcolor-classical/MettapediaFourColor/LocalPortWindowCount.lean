import MettapediaFourColor.LocalPortJointCount

/-!
# Counting by the independent coordinates of a disk

Fix the protected readings of the initial colouring. Each assignment
to the windows is realized, and an event read from the assignment
has the same frequency on actual named witnesses as on the product
of the ten-element sets.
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

def sector (H : SimpleGraph W) (p : W → Ink) (z : Fin k → W) (S : J → Ten.Site → Fin k) :=
  Finset.univ.filter fun q => Vertex.Route H p q ∧ Fixed z S p q

omit [NeZero k] in
theorem inside : q ∈ sector H p z S ↔ Vertex.Route H p q ∧ Fixed z S p q := by
  simp only [sector,Finset.mem_filter,Finset.mem_univ,true_and]

def read (z : Fin k → W) (S : J → Ten.Site → Fin k) (E : J → Ten.Palette) (q : W → Ink)
    (i : J) := Function.invFun (Ten.paint (E i)) (q ∘ z ∘ S i)

include b

theorem decoded (frame : Frame p z S E) (x : q ∈ sector H p z S) (i : J) :
    q ∘ z ∘ S i = Ten.paint (E i) (read z S E q i) := by
  obtain ⟨path,fixed⟩ := inside.mp x
  obtain ⟨t,h⟩ := Ten.read (E i) ((b.disk i).legal path)
    ((fixed _ (b.endpoint i 0 (.inl rfl))).trans (frame i).1.symm)
    ((fixed _ (b.endpoint i 4 (.inr rfl))).trans (frame i).2.symm)
  unfold read
  rw [h,Function.leftInverse_invFun (Ten.injective _)]

variable [Fintype J]

theorem tally (frame : Frame p z S E) (P : (W → Ink) → Prop) (A : (J → Ten.Phase) → Prop)
    (compatible : ∀ q ∈ sector H p z S, P q ↔ A (read z S E q)) (u : J → Ten.Phase) :
    ((sector H p z S).filter P).card =
      (Finset.univ.filter A).card * (group H p z S p E u).card := by
  let T := (sector H p z S).filter P
  let Y := Finset.univ.filter A
  have inSet : Set.MapsTo (read z S E) T Y := by
    intro q h
    obtain ⟨m,good⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(compatible _ m).mp good⟩
  have count (v) (hv : v ∈ Y) :
      (T.filter fun q => read z S E q = v) = group H p z S p E v := by
    ext q
    constructor
    · intro h
      obtain ⟨m,e⟩ := Finset.mem_filter.mp h
      have x := (Finset.mem_filter.mp m).1
      have both := inside.mp x
      exact member.mpr ⟨both.1,both.2,fun i => (b.decoded frame x i).trans
        (congrArg (Ten.paint _) (congrFun e i))⟩
    intro h
    obtain ⟨path,fixed,showing⟩ := member.mp h
    have x := inside.mpr ⟨path,fixed⟩
    have e : read z S E q = v := funext fun i =>
      Ten.injective _ ((b.decoded frame x i).symm.trans (showing i))
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨x,(compatible _ x).mpr
      (e.symm ▸ (Finset.mem_filter.mp hv).2)⟩,e⟩
  calc
    T.card = ∑ v ∈ Y, (T.filter fun q => read z S E q = v).card :=
      Finset.card_eq_sum_card_fiberwise inSet
    _ = ∑ _v ∈ Y, (group H p z S p E u).card :=
      Finset.sum_congr rfl fun v h => by rw [count v h]; exact b.uniform _ _
    _ = _ := by simp [Y]

theorem size (frame : Frame p z S E) (u : J → Ten.Phase) :
    (sector H p z S).card = 10 ^ Fintype.card J * (group H p z S p E u).card := by
  simpa [Ten.Phase,Fintype.card_fun] using
    b.tally frame (fun _ => True) (fun _ => True) (fun _ _ => Iff.rfl) u

omit [Fintype J] in
theorem positive [Finite J] (frame : Frame p z S E) (u : J → Ten.Phase) :
    0 < (group H p z S p E u).card := by
  obtain ⟨q,h,f,e⟩ := b.realize .refl frame u
  exact Finset.card_pos.mpr ⟨q,member.mpr ⟨h,f,e⟩⟩

end Windows
end PlanarCuts


end
end FourColor.Augment.Local.Port.Dual
