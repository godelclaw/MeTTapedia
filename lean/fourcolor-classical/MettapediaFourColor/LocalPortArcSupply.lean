import MettapediaFourColor.LocalPortArcSectors

/-!
# One joint exterior for the open wheel

Reserve the colour of the retained petal on selected internal seams.
The smaller map contracts the full wheel. To reopen the petal we
must preserve every one of its exterior edges. Neither of the two
seams touching it can be selected.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k]
namespace Arc


def graph {V : Type} (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj v w := ¬ hidden G x y v ∧ ¬ hidden G x y w ∧ G.Adj v w
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

def Allowed (O : Layout n (s + 2)) (T : Set (Index n)) :=
  0 ∉ T ∧ last n ∉ T ∧ O.Allowed T

def Entry (O : Layout n (s + 2)) (T : Set (Index n)) (w : Word (s + 2)) :=
  ∀ j, w j = w 0 ↔ j = 0 ∨ ∃ i ∈ T, O.start i = j

variable {O : Layout n (s + 2)} {L : Layout n k} (a : Align O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.order
local notation "H" => petal R d (-(last n))
local notation "b" => shrink (s := s) H z

include a in
theorem allowed {T} (t : Allowed O T) : L.Allowed T := by
  intro i hi hj
  rw [a.same _ (fun h => t.2.1 (h ▸ hi))]
  exact t.2.2 _ hi hj

include a in
theorem same {i} {j : ℕ} (hj : j ≤ s) :
    L.start i = (j : Fin k) ↔ O.start i = atSlot j := by
  have eq := a.count i.val (by omega)
  have l := a.bound i
  rw [a.fits.start,a.shape.start,← eq]
  have lt := a.lt
  rw [Fin.ext_iff,Fin.ext_iff,index _ l,index _ hj,Fin.val_natCast,Fin.val_natCast,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

omit [Finite V] [G.LocallyFinite] in
theorem outside_hub {v : V} (h : ¬ hidden G d.fst H v) (ne : v ≠ H) :
    v ∉ core G d.fst := fun k => h ⟨k,ne⟩

theorem supply {T} (t : Allowed O T) (small : Supply G d.fst) :
    ∃ p, Vertex.Proper (graph G d.fst H) p ∧ Entry O T (p ∘ b) := by
  obtain ⟨p,c,paint,entry⟩ := L.furnish geo d degree profile a.order (allowed a t) small
  have coreH : H ∈ core G d.fst := .inr (petal_adjacent R d _)
  let q := fun v => if v = H then c else p v
  have kept : q H = c := ite_eq_left rfl
  have outside {v} (h : v ∉ core G d.fst) : q v = p v :=
    ite_eq_right (fun e : v = H => h (e.symm ▸ coreH))
  have clear {v} (hv : ¬ hidden G d.fst H v) (link : G.Adj H v) : q v ≠ c := by
    have ov := outside_hub d hv link.ne.symm
    rw [outside ov]
    refine paint.other _ ?_ ov ⟨H,petal_adjacent R d _,link⟩
    rintro ⟨i,hi,rfl⟩
    rw [L.seam_eq] at link
    rcases (GeometricWheelIndependentHats.petal_seam_iff _ _ _ _ _ _).mp link with e|e
    · exact t.2.1 ((neg_injective e).symm ▸ hi)
    have zero : i = 0 := by
      rw [neg_last] at e
      exact neg_eq_zero.mp (add_right_cancel (e.symm.trans (zero_add _).symm))
    exact t.1 (zero ▸ hi)
  refine ⟨q,?_,?_⟩
  · rintro v w ⟨hv,hw,e⟩
    by_cases vH : v = H
    · subst v
      rw [kept]
      exact (clear hw e).symm
    by_cases wH : w = H
    · subst w
      rw [kept]
      exact clear hv e.symm
    have ov := outside_hub d hv vH
    have ow := outside_hub d hw wH
    rw [outside ov,outside ow]
    exact paint.proper v w ov ow e
  intro j
  rcases cases j with rfl|⟨j,hj,rfl⟩
  · exact iff_of_true rfl (.inl rfl)
  have nz : atSlot (s := s) j ≠ 0 := fun eq => by
    have := index j hj
    rw [eq,Fin.val_zero] at this
    omega
  rw [Function.comp_apply,Function.comp_apply,at_zero,at_slot _ _ hj,kept,
    outside (L.outermost geo d degree profile a.order _).1,or_iff_right nz]
  exact (entry _).trans (exists_congr fun _ => and_congr_right fun _ => same a hj)

theorem proper {p} (ok : Vertex.Proper (graph G d.fst H) p) : Proper (p ∘ b) := by
  intro j
  obtain ⟨i,_,c⟩ := forward a geo d degree profile j
  exact ok ⟨off a geo d degree profile _,off a geo d degree profile _,
    (Corner.rotate R geo.triangular c).1.symm⟩

end Arc
end
end FourColor.Augment.Local.Port.Wheel
