import MettapediaFourColor.LocalPortDuplexReorient

/-!
# Every field at the four-element boundary has a partner in each of two directions
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord Port.Dual.Moment
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}

theorem four_cases {U : Type} {s : Finset U} {p q r t u : U}
    (b : s.card ≤ 4) (i : p ∈ s) (j : q ∈ s) (k : r ∈ s) (l : t ∈ s)
    (pq : p ≠ q) (pr : p ≠ r) (pt : p ≠ t) (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t)
    (h : u ∈ s) : u = p ∨ u = q ∨ u = r ∨ u = t := by
  classical
  have e : ({p,q,r,t} : Finset U) = s := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl
      exacts [i,j,k,l]
    simpa [pq,pr,pt,qr,qt,rt] using b
  rw [← e] at h
  simpa using h

def Full (S : Finset (W → Ink)) (e : Ink) := ∀ p ∈ S, ∃ q ∈ S, p ≠ q ∧ Line p q e

theorem cover4 {A B T : Finset (W → Ink)}
    (lim : T.card ≤ 4) (l : Reaches A T e) (r : Reaches B T e)
    (ne : ∀ p ∈ A, ∀ q ∈ B, ¬ Line p q e) : Full T e := by
  obtain ⟨a,ma,p,hp,q,hq,pq,ap,s⟩ := l
  obtain ⟨b,mb,r,hr,t,ht,rt,br,u⟩ := r
  have k {x y} (v : Line a x e) (w : Line b y e) : x ≠ y := by
    rintro rfl
    exact ne _ ma _ mb (v.trans w.symm)
  intro x hx
  rcases four_cases lim hp hq hr ht pq (k ap br) (k ap (br.trans u)) (k (ap.trans s) br)
      (k (ap.trans s) (br.trans u)) rt hx with rfl|rfl|rfl|rfl
  · exact ⟨_,hq,pq,s⟩
  · exact ⟨_,hp,pq.symm,s.symm⟩
  · exact ⟨_,ht,rt,u⟩
  exact ⟨_,hr,rt.symm,u.symm⟩

theorem rotated : p ∈ fibre S x y z (goal a b c d) t t ↔
    p ∈ fibre S y x (rot z) (goal d b c a) t t := by
  rw [at_fibre,at_fibre]
  constructor
  · rintro ⟨h,i,j,k⟩
    refine ⟨h,j,i,?_⟩
    funext l
    fin_cases l
    exacts [congrFun k 3,congrFun k 4,congrFun k 5,congrFun k 0,congrFun k 1,congrFun k 2]
  rintro ⟨h,i,j,k⟩
  refine ⟨h,j,i,?_⟩
  funext l
  fin_cases l
  exacts [congrFun k 3,congrFun k 4,congrFun k 5,congrFun k 0,congrFun k 1,congrFun k 2]

variable [Fintype W] [G.LocallyFinite] {R : Data G}

variable (l : Block G R x y z S)
include l

theorem full₁ (m : Names a b c d) (t : Ink) :
    Full (fibre S x y z (goal a b c d) t t) (a + b) :=
  cover4 (at_most l m t) (side l m t) (other l m t) fun _ hp _ hq => apart l m hp hq

theorem full₂ (m : Names a b c d) (t : Ink) :
    Full (fibre S x y z (goal a b c d) t t) (a + c) := by
  have n : Names d b c a := ⟨m.bd.symm,m.cd.symm,m.ad.symm,m.bc,m.ab.symm,m.ac.symm⟩
  rw [twin m.acbd,add_comm]
  intro p hp
  obtain ⟨q,hq,k,f⟩ := full₁ l.rot n t p (rotated.mp hp)
  exact ⟨q,rotated.mpr hq,k,f⟩

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
