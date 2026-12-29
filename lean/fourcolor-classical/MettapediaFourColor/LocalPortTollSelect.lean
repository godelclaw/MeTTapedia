import MettapediaFourColor.LocalPortTollPrune
import MettapediaFourColor.LocalPortTollEuler

/-!
# Five pairwise vertex-disjoint contacts in one triangulation
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Dual.Moment Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {S : Finset W} {x y : W}

def Packing (G : SimpleGraph W) (S : Finset W) (m : ℕ) :=
  ∃ w : Fin m × Bool ↪ W, (∀ i, w i ∈ S) ∧ ∀ i, G.Adj (w (i,false)) (w (i,true))

theorem packing (alive : Alive G S) (tight : ∀ x ∈ S, Crowded G x)
    {m : ℕ} (size : 3 * m ≤ S.card) : Packing G S m := by
  induction m generalizing S with
  | zero =>
    exact ⟨⟨fun i => Fin.elim0 i.1,fun i => Fin.elim0 i.1⟩,
      fun i => Fin.elim0 i.1,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨p,hp,q,hq,e,U,sub,a,b,live,lim⟩ :=
      trim alive tight (Finset.card_pos.mp (by omega))
    obtain ⟨w,ok,d⟩ := ih live (fun z hz => tight _ (sub hz)) (by omega)
    let f := fun t : Fin (m+1) × Bool =>
      Fin.cases (motive := fun _ => W) (if t.2 then q else p) (fun i => w (i,t.2)) t.1
    have inj : Function.Injective f := by
      rintro ⟨i,c⟩ ⟨j,l⟩
      cases i using Fin.cases <;> cases j using Fin.cases
      · cases c <;> cases l <;> simp [f,e.ne,e.ne.symm]
      · intro h
        rename_i j
        have u := ok (j,l)
        change (if c then q else p) = w (j,l) at h
        cases c
        · exact (a ((show p = _ from h).symm ▸ u)).elim
        · exact (b ((show q = _ from h).symm ▸ u)).elim
      · intro h
        rename_i i
        have u := ok (i,c)
        change w (i,c) = (if l then q else p) at h
        cases l
        · exact (a ((show _ = p from h) ▸ u)).elim
        · exact (b ((show _ = q from h) ▸ u)).elim
      · intro h
        rename_i i j
        have hc : (i,c) = (j,l) := w.injective h
        exact congrArg (fun t : Fin m × Bool => (t.1.succ,t.2)) hc
    refine ⟨⟨f,inj⟩,?_,?_⟩
    · rintro ⟨i,c⟩
      cases i using Fin.cases with
      | zero =>
        cases c
        · exact hp
        · exact hq
      | succ i => exact sub (ok (i,c))
    intro i
    cases i using Fin.cases with
    | zero => exact e
    | succ i => exact d i

open Port.Height.Flood

variable [Fintype W] [G.LocallyFinite] {R : Data G}

theorem mem_involved :
    x ∈ involved G ↔ G.degree x = 5 ∧ ∃ y, G.Adj x y ∧ G.degree y = 5 := by
  simp [involved,Fives,rim_fives,Finset.Nonempty]

theorem awake : Alive G (involved G) := by
  intro x h
  obtain ⟨f,y,e,g⟩ := mem_involved.mp h
  exact ⟨y,mem_friends.mpr ⟨mem_involved.mpr ⟨g,x,e.symm,f⟩,e⟩⟩

theorem select (geo : WheelGeometricDomain.Data R) (size : 15 ≤ (involved G).card) :
    Packing G (Fives G) 5 := by
  obtain ⟨w,h,e⟩ := packing (G := G) awake
    (fun _ m => on_five geo (mem_involved.mp m).1) (m := 5) size
  exact ⟨w,fun i => (Finset.mem_filter.mp (h i)).1,e⟩

structure Contacts (G : SimpleGraph W) [G.LocallyFinite] : Prop where
  budget : 72 ≤ ∑ x, debit G x
  darts : 24 ≤ Relay.partners G
  vertices : 15 ≤ (involved G).card
  pairs : Packing G (Fives G) 5

theorem network (geo : WheelGeometricDomain.Data R) (quiet : Quiet R)
    (balance : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12) :
    Contacts G := by
  obtain ⟨a,b⟩ := contacts geo quiet balance
  exact ⟨pressure geo quiet balance,a,b,select geo b⟩

theorem Contacts.touch (h : Contacts G) : ¬Relay.Separate G := by
  intro sep
  have q := h.darts
  rw [Relay.none sep] at q
  omega

end

end FourColor.Augment.Local.Straight.Surround.Toll
