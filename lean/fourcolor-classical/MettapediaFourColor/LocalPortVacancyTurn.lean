import MettapediaFourColor.LocalPortFiveSend
import MettapediaFourColor.LocalPortPairedLink

/-!
# An explicit colour and at most one exterior switch per pentagon

Leave position zero free. Read the other four colours in order. When
they are all different, switch the first position to the third colour
unless those two positions are linked. Then use the second and fourth.
The same field determines both links.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

namespace Vacancy

abbrev Linked (G : SimpleGraph W) (p : W → Ink) (l : Fin 4 → W) (i j : Fin 4) :=
  (Vertex.chains G p (p (l i) + p (l j))).Reachable (l i) (l j)

variable {z : Fin 5 → W} {l : Fin 4 → W}

def read (z : Fin 5 → W) : Fin 4 → W := fun i => z i.succ

theorem uncross (disk : Divides G z) (inv : Function.Injective (p ∘ read z))
    (first : Linked G p (read z) 0 2) (second : Linked G p (read z) 1 3) : False := by
  let l := read z
  let a := p (l 0) + p (l 2)
  have s (i j : Fin 4) (n : i ≠ j) : p (l i) ≠ p (l j) := fun e => n (inv e)
  have colors : a = p (l 1) + p (l 3) ∧ bit a (p (l 1)) ≠ bit a (p (l 2)) :=
    (show ∀ i j k l : Ink, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      i+k = j+l ∧ bit (i+k) j ≠ bit (i+k) k by decide +kernel) _ _ _ _
      (s 0 1 (by decide)) (s 0 2 (by decide)) (s 0 3 (by decide))
      (s 1 2 (by decide)) (s 1 3 (by decide)) (s 2 3 (by decide))
  obtain ⟨j,ne,_,cut⟩ := disk p a 2 colors.2
  have o : between 2 j 1 ↔ between 2 j 3 := cut.fixed first
  have b := second
  change (Vertex.chains G p (p (l 1) + p (l 3))).Reachable _ _ at b
  rw [← colors.1] at b
  have m : between 2 j 2 ↔ between 2 j 4 := cut.fixed b
  exact (show ∀ i : Fin 5, i ≠ 2 → (between 2 i 1 ↔ between 2 i 3) →
    ¬ (between 2 i 2 ↔ between 2 i 4) by decide +kernel) j ne o m

theorem replacement (inv : Function.Injective (p ∘ l)) {i j : Fin 4} (ne : i ≠ j)
    (apart : ¬Linked G p l i j) :
    ∃ r, Vertex.Step G p r ∧
      ∀ k, r (l k) = if k = i then p (l j) else p (l k) := by
  have nz : p (l i) + p (l j) ≠ 0 := fun h => ne (inv ((ink_zero _ _).mp h))
  refine ⟨_,⟨_,nz,l i,rfl⟩,?_⟩
  intro k
  split
  · next e => rw [e]; apply Paired.flip_root
  · next out =>
    by_cases eq : k = j
    · subst k
      exact ite_eq_right apart
    exact Paired.flip_off (fun h => out (inv h.symm)) (fun h => eq (inv h.symm))

def adjust (v : Fin 4 → Ink) (ac : Prop) : Fin 4 → Ink :=
  if Function.Injective v then
    if ac then fun i => if i = 1 then v 3 else v i
    else fun i => if i = 0 then v 2 else v i
  else v

theorem realize (disk : Divides G z) (p : W → Ink) :
    ∃ r, (p = r ∨ Vertex.Step G p r) ∧
      r ∘ read z = adjust (p ∘ read z) (Linked G p (read z) 0 2) := by
  unfold adjust
  split
  · next inv =>
    split
    · next ac =>
      obtain ⟨r,m,h⟩ := replacement inv (by decide : (1 : Fin 4) ≠ 3) (uncross disk inv ac)
      exact ⟨r,.inr m,funext h⟩
    · next off =>
      obtain ⟨r,m,h⟩ := replacement inv (by decide : (0 : Fin 4) ≠ 2) off
      exact ⟨r,.inr m,funext h⟩
  · exact ⟨p,.inl rfl,rfl⟩

/-- Two-bit code in increasing order, with the low bit first. -/
def spare (v : Fin 4 → Ink) : Ink :=
  if (0,0) ∈ Set.range v then
    if (1,0) ∈ Set.range v then
      if (0,1) ∈ Set.range v then (1,1) else (0,1)
    else (1,0)
  else (0,0)

theorem free (v : Fin 4 → Ink) (ac : Prop) :
    spare (adjust v ac) ∉ Set.range (adjust v ac) := by
  have no : ¬Function.Injective (adjust v ac) := by
    unfold adjust
    split
    · split
      · intro same
        exact (by decide : (1 : Fin 4) ≠ 3) (same (by simp))
      · intro same
        exact (by decide : (0 : Fin 4) ≠ 2) (same (by simp))
    · assumption
  intro h
  apply no
  refine ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,by decide +kernel⟩).1
  intro c
  change c ∈ Set.range (adjust v ac)
  unfold spare at h
  split at h
  · next a =>
    split at h
    · next b =>
      split at h
      · next t =>
        rcases (show ∀ x : Ink, x = (0,0) ∨ x = (1,0) ∨ x = (0,1) ∨ x = (1,1)
          by decide +kernel) c with rfl|rfl|rfl|rfl
        exacts [a,b,t,h]
      · contradiction
    · contradiction
  · contradiction

variable [DecidableEq W] [G.LocallyFinite] [Finite W]

theorem send_one (d : Triple.Atlas R) (five : G.degree x = 5)
    (e : G.Adj x y) (m : x ∈ t) (ok : Vertex.Proper (erase G (· ∈ t)) q) :
    ∃ z : Fin 5 → W, RimAt R x z ∧ z 0 = y ∧
      ∃ r, (q = r ∨ Vertex.Step (erase G (· ∈ t)) q r) ∧
        r ∘ read z = adjust (q ∘ read z) (Linked (erase G (· ∈ t)) q (read z) 0 2) ∧
        Vertex.Proper (erase G (· ∈ (insert y t).erase x))
          (Function.update r x (spare (r ∘ read z))) := by
  obtain ⟨z,f,start⟩ := RimAt.around d.geo five e
  have disk : Divides (erase G (· ∈ t)) z := by
    intro w a i turn
    obtain ⟨j,n,u,g,v,k⟩ := d.five f w a i turn
    refine ⟨j,n,u,g,?_,k⟩
    intro r l edge same
    exact v ⟨fun hr => edge.1 (hr.symm ▸ m),fun hl => edge.2.1 (hl.symm ▸ m),edge.2.2⟩ same
  obtain ⟨r,step,hr⟩ := realize disk q
  have path : Vertex.Route (erase G (· ∈ t)) q r :=
    step.elim (fun h => h ▸ Relation.ReflTransGen.refl) Relation.ReflTransGen.single
  refine ⟨z,f,start,r,step,hr,fill_free
    (reopen (Finset.subset_insert y _) (Vertex.route_proper ok path)) _ ?_⟩
  have gone : spare (r ∘ read z) ∉ Set.range (r ∘ read z) := by rw [hr]; exact free _ _
  intro i out edge
  obtain ⟨j,rfl⟩ := f.covers edge
  by_cases zero : j = 0
  · subst j
    exact (out (Finset.mem_insert.mpr (.inl start))).elim
  obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero zero
  exact fun eq => gone ⟨l,eq⟩

end Vacancy
end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
