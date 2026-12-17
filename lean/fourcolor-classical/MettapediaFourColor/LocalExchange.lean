import MettapediaFourColor.LocalHistory
import MettapediaFourColor.LocalSides
import MettapediaFourColor.LocalReference

/-!
# Paying for a change at simultaneously exposed sites

If every extra compulsory edge touches a free site of the *same*
matching, each displaced partner can be charged to a different
old free site. A reduction in the number of compulsory edges then
suffices even without an immediate decrease in deficiency.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M : SimpleGraph V} {p q : V → F2}
  {X D : Finset V}

theorem NeutralPath.fixed {ok : Region V} {a b : Actual G}
    (sealed : ∀ t : Actual G, Leg ok a t → value t ≤ value a → t.val.1 = a.val.1)
    (path : NeutralPath ok a b) : b.val.1 = a.val.1 := by
  induction path with
  | refl => rfl
  | @tail c d _ last ih =>
    apply sealed
    · simpa only [Leg,ih] using last.1
    simpa only [value,ih] using last.2

/-- Charge a new free site either to itself or along a two-edge
alternating path to a formerly free site. -/
theorem reimburse (s : State G M p) (h : Good G q)
    (cover : ∀ i j, (req G q).Adj i j → ¬M.Adj i j → Free M i ∨ Free M j) :
    rank (pad (req G q) M) ≤ rank M := by
  let N := pad (req G q) M
  have t : State G N q := pad_state h ⟨s.sub,s.unique⟩
  let R (i k : V) := Free M k ∧ (i = k ∨ ∃ j, M.Adj i j ∧ N.Adj j k)
  have route (i) (a : Free N i) : ∃ k, R i k := by
    by_cases f : Free M i
    · exact ⟨i,f,.inl rfl⟩
    obtain ⟨j,e⟩ := not_forall_not.mp f
    have d : Reject (req G q) i j :=
      Classical.byContradiction fun z => a _ (.inr ⟨e,z⟩)
    rcases d with ⟨k,b,_⟩|⟨k,b,n⟩
    · exact (a k (.inl b)).elim
    exact ⟨k,(cover _ _ b (fun r => n (s.unique r e.symm))).resolve_left
      (fun z => z _ e.symm),.inr ⟨j,e,.inl b⟩⟩
  choose! f hf using route
  refine Finset.card_le_card_of_injOn f (fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hf x (Finset.mem_filter.mp hx).2).1⟩) ?_
  intro x hx y hy d
  have u := (Finset.mem_filter.mp hx).2
  have v := (Finset.mem_filter.mp hy).2
  have l := (hf x u).2
  have r := (hf y v).2
  rw [d] at l
  rcases l with l|⟨i,a,b⟩ <;> rcases r with r|⟨j,c,e⟩
  · exact l.trans r.symm
  · exact (u _ (l.symm ▸ e.symm)).elim
  · exact (v _ (r.symm ▸ b.symm)).elim
  have ij := t.unique b.symm e.symm
  subst j
  exact s.unique a.symm c.symm

def Supported (G : SimpleGraph V) (p q : V → F2) (X : Finset V) : Prop :=
  ∀ i j, (req G q).Adj i j → ¬(req G p).Adj i j → i ∈ X ∨ j ∈ X

theorem Supported.exchange (h : Good G q) (e : Together G p X)
    (l : Supported G p q X) :
    ∃ M N, State G M p ∧ State G N q ∧ Compatible G M N p ∧
      rank M = deficit G p ∧ rank N ≤ rank M := by
  obtain ⟨A,s,a,f⟩ := e
  have t := pad_state h (P := A) ⟨s.sub,s.unique⟩
  refine ⟨_,_,s,t,(exact_repair s ⟨t.sub,t.unique⟩).mpr ⟨q,t⟩,a,reimburse s h ?_⟩
  intro i j k n
  exact (l i j k (fun b => n (forced s b))).imp (f i) (f j)

theorem Supported.better (s : Good G p) (h : Good G q) (e : Together G p X)
    (l : Supported G p q X) (cost : size (req G q) < size (req G p)) :
    Better G p q := by
  obtain ⟨_,_,_,t,_,a,b⟩ := l.exchange h e
  have d := minimum t
  have y := accounting s h
  have z := delta (req G p) (req G q)
  unfold Better
  unfold released at *
  refine ⟨h,?_⟩
  omega

theorem Core.transfer (c : Core G p D) (h : Good G q)
    {x y : V} (a : x ∈ D) (b : y ∈ D) (d : p x ≠ p y)
    (l : Supported G p q {x,y}) (cost : size (req G q) < size (req G p)) :
    Better G p q :=
  l.better c.good h (c.across a b d) cost

end
end FourColor.Augment.Local
