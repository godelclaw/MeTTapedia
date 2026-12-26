import MettapediaFourColor.LocalPortChamberConflict

/-!
# Free recolouring of an entire binary layer

The low bit partitions the vertices. A compatible high bit
two-colours each induced subgraph. Within a low bit we can
synchronize a pair unless every lift separates it. Synchronization
in opposite bits can be performed simultaneously.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}


def graph (H : SimpleGraph W) (b : W → F2) : SimpleGraph W where
  Adj x y := H.Adj x y ∧ b x = b y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem mono (path : (graph H b).Reachable i j) : b i = b j := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail _ e ih => exact ih.trans e.2

abbrev Lift (H : SimpleGraph W) (b : W → F2) (p : W → Ink) :=
  Vertex.Proper H p ∧ ∀ x, bit (ink 2) (p x) = b x

abbrev Viable (H : SimpleGraph W) (b : W → F2) := ∃ p, Lift H b p

theorem bit_eq (u : Ink) : bit (ink 2) u = u.2 :=
  (show ∀ x : Ink, bit (ink 2) x = x.2 by decide +kernel) u

theorem viable_iff : Viable H b ↔
    ∃ a : W → F2, ∀ ⦃x y⦄, (graph H b).Adj x y → a x ≠ a y := by
  constructor
  · rintro ⟨p,h,t⟩
    refine ⟨fun i => (p i).1,fun i j e r => h e.1 (Prod.ext r ?_)⟩
    rw [← bit_eq,← bit_eq,t,t,e.2]
  rintro ⟨a,h⟩
  refine ⟨fun i => (a i,b i),fun i j e r => h ⟨e,congrArg Prod.snd r⟩
    (congrArg Prod.fst r), fun i => bit_eq _⟩

theorem underlying (l : Lift H b p) : Vertex.chains H p (ink 2) = graph H b := by
  ext i j
  change (H.Adj i j ∧ p i + p j = ink 2) ↔ H.Adj i j ∧ b i = b j
  apply and_congr_right
  intro e
  rw [← l.2 i,← l.2 j]
  exact (show ∀ u v : Ink, u ≠ v → (u + v = ink 2 ↔ bit (ink 2) u = bit (ink 2) v)
    by decide +kernel) _ _ (l.1 e)

def Forced (H : SimpleGraph W) (b : W → F2) (i j : W) :=
  ∀ p, Lift H b p → p i ≠ p j

theorem forces_path (l : Viable H b) (same : b i = b j) (e : Forced H b i j) :
    (graph H b).Reachable i j := by
  obtain ⟨p,h⟩ := l
  by_contra no
  rw [← underlying h] at no
  have v : Lift H b (Vertex.flip H p (ink 2) i) := by
    refine ⟨Vertex.flip_proper h.1,fun j => ?_⟩
    unfold Vertex.flip
    split <;> simp only [same_bit,h.2]
  apply e _ v
  have eq := (show ∀ x y : Ink, bit (ink 2) x = bit (ink 2) y → x ≠ y →
    x + ink 2 = y by decide +kernel) _ _ ((h.2 i).trans (same.trans (h.2 j).symm)) (e _ h)
  simp only [Vertex.flip,ite_eq_left Reachable.rfl,ite_eq_right no,eq]

theorem paste {s t : W} (a : ¬Forced H b i j) (d : ¬Forced H b s t)
    (left : b i = 0) (right : b j = 0) (low : b s = 1) (high : b t = 1) :
    ∃ p, Lift H b p ∧ p i = p j ∧ p s = p t := by
  unfold Forced at a d
  push Not at a d
  obtain ⟨p,h,pair⟩ := a
  obtain ⟨q,k,other⟩ := d
  let r (x) := if b x = 0 then p x else q x
  have tag (x) : bit (ink 2) (r x) = b x := by
    unfold r
    split
    · exact h.2 _
    · exact k.2 _
  refine ⟨r,⟨fun x y e f => ?_,tag⟩,by simp [r,left,right,pair],by simp [r,low,high,other]⟩
  have eq := (tag x).symm.trans ((congrArg _ f).trans (tag y))
  unfold r at f
  rw [eq] at f
  split at f
  · exact h.1 e f
  exact k.1 e f

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
