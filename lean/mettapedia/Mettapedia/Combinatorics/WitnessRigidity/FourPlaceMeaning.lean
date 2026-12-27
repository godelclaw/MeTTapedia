import Mettapedia.Combinatorics.WitnessRigidity.FourPlaceMinimum

/-!
# The numbered constraints are exactly the anchored disjoint-swap equations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FourPlace
open Finset Equiv EdgeRank PlaceArc
open scoped Classical

variable {K : Type*} [Field K]

def dirs : Fin 3 → Letter × Letter × Letter :=
  ![(1,2,3),(2,1,3),(3,1,2)]

def axis (q : Fin 3) : Perm Letter := Equiv.swap 0 (dirs q).1
def other (q : Fin 3) : Perm Letter := Equiv.swap (dirs q).2.1 (dirs q).2.2

def equation (w : Perm Letter → Bool) (q : Fin 3) (p : Perm Letter) :=
  (w p).toNat + (w (p * axis q * other q)).toNat =
    (w (p * axis q)).toNat + (w (p * other q)).toNat

theorem bool_iff (a b c d : Bool) :
    Pairs a b c d ↔ a.toNat + d.toNat = b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> unfold Pairs <;> decide

theorem geometry : ∀ i : Index,
    let (a,b,c,d) := quad i
    let q := Fin.ofNat 3 (i.val / 6)
    (∀ x, perm b x = (perm a * axis q) x) ∧
    (∀ x, perm c x = (perm a * other q) x) ∧
    (∀ x, perm d x = (perm a * axis q * other q) x) := by
  decide +kernel

theorem numbered (w : Perm Letter → Bool) (i : Index) :
    test (w ∘ perm) i ↔ equation w (Fin.ofNat 3 (i.val/6)) (perm (quad i).1) := by
  have g := geometry i
  unfold test
  rcases h : quad i with ⟨a,b,c,d⟩
  rw [h] at g
  simp only [Function.comp_apply,bool_iff,equation,Equiv.ext g.1,Equiv.ext g.2.1,Equiv.ext g.2.2]

theorem covers : ∀ q : Fin 3, ∀ j : Point, ∃ i : Index,
    let (a,b,c,d) := quad i
    Fin.ofNat 3 (i.val / 6) = q ∧ (a = j ∨ b = j ∨ c = j ∨ d = j) := by
  decide +kernel

theorem face_indices : ∀ i : Letter, ∀ j : Point,
    let (a,b,c,d,e,f) := six i
    perm j i = i ↔ j = a ∨ j = b ∨ j = c ∨ j = d ∨ j = e ∨ j = f := by
  decide +kernel

theorem fixed_iff (w : Perm Letter → Bool) (i : Letter) :
    fixed (w ∘ perm) i ↔ ∀ p : Perm Letter, p i = i → w p = true := by
  have eq := face_indices i
  unfold fixed
  rcases h : six i with ⟨a,b,c,d,e,f⟩
  simp only [h] at eq
  constructor
  · intro ok p hp
    obtain ⟨j,rfl⟩ := onto p
    rcases (eq j).mp hp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all only [Function.comp_apply]
  intro ok
  exact ⟨ok _ ((eq a).mpr (by simp)),ok _ ((eq b).mpr (by simp)),
    ok _ ((eq c).mpr (by simp)),ok _ ((eq d).mpr (by simp)),
    ok _ ((eq e).mpr (by simp)),ok _ ((eq f).mpr (by simp))⟩

def Anchored (s : Finset Index) :=
  ∀ w : Perm Letter → Bool, w 1 = true →
    (∀ i ∈ s, equation w (Fin.ofNat 3 (i.val/6)) (perm (quad i).1)) →
    ∃ j : Letter, ∀ p : Perm Letter, p j = j → w p = true

theorem iff_anchored (s : Finset Index) : Suffices s ↔ Anchored s := by
  constructor
  · intro h w one eq
    obtain ⟨i,hi⟩ := h (w ∘ perm) (by simpa only [Function.comp_apply,anchor])
      (fun j hj => (numbered w j).mpr (eq j hj))
    exact ⟨i,(fixed_iff w i).mp hi⟩
  intro h u start ok
  have bij : Function.Bijective perm :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto,by
      rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]; decide⟩
  let e := Equiv.ofBijective perm bij
  let w := u ∘ e.symm
  have eq : w ∘ perm = u := funext (fun i => congrArg u (e.symm_apply_apply i))
  have one : w 1 = true := by
    rw [← anchor]
    exact (congrFun eq 0).trans start
  obtain ⟨j,hj⟩ := h w one (fun i hi => (numbered w i).mp (by rw [eq]; exact ok i hi))
  exact ⟨j,eq ▸ (fixed_iff w j).mpr hj⟩

theorem minimum_anchored :
    IsLeast {k : ℕ | ∃ s : Finset Index, Anchored s ∧ s.card = k} 12 := by
  simp only [← iff_anchored]
  exact minimum

end Mettapedia.Combinatorics.WitnessRigidity.FourPlace
