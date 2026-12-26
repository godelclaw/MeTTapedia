import MettapediaFourColor.LocalPortSeamRequire

/-!
# Simultaneously matching the colours along all six terminal regions

Reverse entire components in the first field for the odd terminals,
and in the second for the even ones. Within each field the three
components are distinct and avoid all terminals of the other layer.
The common path equation propagates the resulting agreements.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

open Bend
variable {x y k w s t : W} {a : Bool}

variable {r : Fin 3 → W}

def Masks (H : SimpleGraph W) (b : W → F2) (p q : W → Ink) (r : Fin 3 → W)
    (x : W) := ∃ i, (graph H b).Reachable (r i) x ∧ p (r i) ≠ q (r i)

theorem switch (hp : Lift H b p) (S : W → Prop)
    (closed : ∀ ⦃i j⦄, (graph H b).Adj i j → S i → S j) :
    Lift H b (fun x => if S x then p x + ink 2 else p x) := by
  let f (i) := if S i then p i + ink 2 else p i
  have tag (i) : bit (ink 2) (f i) = b i := by
    unfold f
    split <;> simp only [same_bit,hp.2]
  refine ⟨fun i j e eq => ?_,tag⟩
  have same : b i = b j := (tag _).symm.trans ((congrArg (bit (ink 2)) eq).trans (tag _))
  have link : (graph H b).Adj i j := ⟨e,same⟩
  dsimp only at eq
  by_cases h : S i
  · rw [ite_eq_left h,ite_eq_left (closed link h)] at eq
    exact hp.1 e (add_right_cancel eq)
  have no : ¬S j := fun v => h (closed link.symm v)
  rw [ite_eq_right h,ite_eq_right no] at eq
  exact hp.1 e eq

theorem match_three (hp : Lift H b p) (hq : Lift H c q)
    (sep : Bend.Apart H b r) (tag : ∀ i, b (r i) = c (r i)) :
    ∃ t, Lift H b t ∧ (∀ i, t (r i) = q (r i)) ∧
      ∀ j, (∀ i, b (r i) ≠ b j) → t j = p j := by
  let S := Masks H b p q r
  have preserve : ∀ ⦃i j⦄, (graph H b).Adj i j → S i → S j := by
    rintro i j edge ⟨k,path,ne⟩
    exact ⟨k,path.trans edge.reachable,ne⟩
  refine ⟨_,switch hp S preserve,fun i => ?_,fun j far => ?_⟩
  · by_cases s : S (r i)
    · rw [ite_eq_left s]
      obtain ⟨k,path,ne⟩ := s
      rw [sep k i path] at ne
      exact (show ∀ x y : Ink, bit (ink 2) x = bit (ink 2) y →
        x ≠ y → x + ink 2 = y by decide +kernel) _ _
        ((hp.2 _).trans ((tag i).trans (hq.2 _).symm)) ne
    rw [ite_eq_right s]
    exact Classical.byContradiction fun ne => s ⟨i,.rfl,ne⟩
  have no : ¬ S j := by
    rintro ⟨i,path,_⟩
    exact far i (mono path)
  simp only [ite_eq_right no]

def Anchored (H : SimpleGraph W) (z : Fin 6 → W) (b c : W → F2) (i : W) :=
  ∃ j, (Common H b c).Reachable (z j) i

theorem together (l : Tight H z b c) (disk : Divides H z) :
    ∃ p q, Lift H b p ∧ Lift H c q ∧ ∀ i, Anchored H z b c i → p i = q i := by
  obtain ⟨p,hp⟩ := l.left.1
  obtain ⟨q,hq⟩ := l.right.1
  have tag := same_rim l.left.2.1 l.right.2.1
  obtain ⟨p',hp',pt,pp⟩ := match_three hp hq (apart disk l.left)
    (fun i => tag (Bend.pos true i))
  obtain ⟨q',hq',qt,qq⟩ := match_three hq hp (apart disk l.right)
    (fun i => (tag (Bend.pos false i)).symm)
  have ok (i) : p' (z i) = q' (z i) := by
    obtain ⟨a,j,rfl⟩ := index_split i
    change p' (Bend.ends z a j) = q' (Bend.ends z a j)
    cases a
    · exact (pp _ (fun k => by rw [Bend.read l.left.2.1,Bend.read l.left.2.1]; decide)).trans
        (qt j).symm
    exact (pt j).trans
      (qq _ (fun k => by rw [Bend.read l.right.2.1,Bend.read l.right.2.1]; decide)).symm
  refine ⟨p',q',hp',hq',?_⟩
  rintro i ⟨j,path⟩
  exact (show ∀ x y u v : Ink, x = y → x + y = u + v → u = v
    by decide +kernel) _ _ _ _ (ok j) (Bend.phase hp' hq' path)


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
