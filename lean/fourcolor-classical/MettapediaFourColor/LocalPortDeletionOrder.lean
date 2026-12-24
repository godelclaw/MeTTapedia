import MettapediaFourColor.LocalPortOffers

/-!
# Removing contacts with no pair of returning exits

Remove any vertex without an offer to the current set. A subset
supporting offers at all its vertices survives every such removal.
Conversely, if every nonempty subset has a removable vertex, there
is a list deleting them all. This test refers only to the rotation,
degrees, and the set of centres permitted to be isolated.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
variable {R : Data G} {h : W} {J Y : Fin 7 → W}
  {S : W → Prop} {r : Fin 6 → W} {e a b : G.Dart}
variable [G.LocallyFinite]

variable {B C : W → Prop}

theorem Offers.enlarge (step : Offers R S B x) (le : ∀ i, B i → C i) : Offers R S C x := by
  cases step with
  | seven s =>
    obtain ⟨h,J,Y,f,sh,r',a,path,l,m⟩ := s
    exact .seven ⟨h,J,Y,f,sh,r',a,path,le _ l,le _ m⟩
  | next f m path l n => exact .next f m path (le _ l) (le _ n)
  | prev f m path l n => exact .prev f m path (le _ l) (le _ n)

def Removes (R : Data G) (S : W → Prop) : List W → Prop
  | [] => True
  | x :: tail => (¬ Offers R S (fun y => y ∈ x :: tail) x) ∧ Removes R S tail

variable {A : Finset W} {L : List W}

theorem Removes.survives (order : Removes R S L)
    (stay : ∀ x, B x → Offers R S B x) (sub : ∀ x, B x → x ∈ L) :
    ∀ x, ¬B x := by
  induction L with
  | nil => simpa using sub
  | cons y l ih =>
    rw [Removes] at order
    have gone : ¬B y := fun b => order.1 ((stay y b).enlarge sub)
    apply ih order.2
    intro x hx
    rcases List.mem_cons.mp (sub x hx) with rfl | m
    · exact (gone hx).elim
    exact m

theorem deletion_order [DecidableEq W] (cut : ∀ T ⊆ A, T.Nonempty →
    ∃ x ∈ T, ¬Offers R S (fun y => y ∈ T) x) :
    ∃ L : List W, L.Nodup ∧ L.toFinset = A ∧ Removes R S L := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|live
    · exact ⟨[],by simp,by simp,trivial⟩
    obtain ⟨x,hx,h⟩ := cut A (by rfl) live
    obtain ⟨l,nodup,eq,g⟩ := ih (A.erase x) (Finset.erase_ssubset hx)
      (fun T hs => cut T (hs.trans (Finset.erase_subset _ _)))
    have ne : x ∉ l := by rw [← List.mem_toFinset,eq]; simp
    have e : (x :: l).toFinset = A := by rw [List.toFinset_cons,eq,Finset.insert_erase hx]
    refine ⟨x :: l,List.nodup_cons.mpr ⟨ne,nodup⟩,e,?_⟩
    rw [Removes]
    exact ⟨fun offer => h (offer.enlarge fun y m => e ▸ List.mem_toFinset.mpr m),g⟩

theorem order_iff [DecidableEq W] :
    (∃ L : List W, L.Nodup ∧ L.toFinset = A ∧ Removes R S L) ↔
    ∀ T ⊆ A, T.Nonempty → ∃ x ∈ T, ¬Offers R S (fun y => y ∈ T) x := by
  refine ⟨?_,deletion_order⟩
  rintro ⟨L,_,rfl,h⟩ T sub ⟨x,hx⟩
  by_contra fail
  have stay (y) (hy : y ∈ T) : Offers R S (fun v => v ∈ T) y :=
    Classical.byContradiction fun no => fail ⟨y,hy,no⟩
  exact h.survives (B := fun v => v ∈ T) stay
    (fun y hy => List.mem_toFinset.mp (sub hy)) x hx

theorem order_or_source [DecidableEq W] [Finite W] (atlas : Atlas R)
    (S : W → Prop) (A : Finset W) :
    (∃ L : List W, L.Nodup ∧ L.toFinset = A ∧ Removes R S L) ∨
    (∃ w : G.Dart, Touch S w ∧
      ∀ p, Defect G w.fst w.snd p → ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q) := by
  by_cases no : ∃ w : G.Dart, Touch S w ∧
      ∀ p, Defect G w.fst w.snd p → ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q
  · exact .inr no
  left
  apply deletion_order
  rintro T _ ⟨x,hx⟩
  have pos := lt_of_lt_of_le (by decide : 0 < 5) (atlas.geo.minimum_degree x)
  obtain ⟨y,adj⟩ := (G.degree_pos_iff_exists_adj x).mp pos
  rcases choose_source (e := dart adj.symm) (S := S) (B := fun v => v ∈ T) atlas hx with
    found | ⟨a,h,n⟩
  · exact (no found).elim
  exact ⟨a.snd,h,n⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
