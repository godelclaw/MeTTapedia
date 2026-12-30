import MettapediaFourColor.LocalPortWeaveReach
import MettapediaFourColor.LocalPortPushRotate

/-!
# Eliminating the interior preserves the joint boundary relation
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Weave
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor Push
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {A : W → Ink → Prop}
  {i j k : W} {S T : Finset W} {n : ℕ}
variable {X : W → Prop} {t : W → Ink}

/-- A region must meet the specified values on all its ports at once. -/
def pin (A : W → Ink → Prop) (X : W → Prop) (t : W → Ink) (i : W) (c : Ink) :=
  A i c ∧ (X i → c = t i)

/-- The only information used about an interior is one feasibility
bit, the mandatory choices at ports, and reachability between ports.
The two proposals are already known at each port. -/
structure Compatible (H : SimpleGraph W) (p q : W → Ink)
    (A : W → Ink → Prop) (X : W → Prop) (t : W → Ink) : Prop where
  local_ok : ∀ S, ¬Blocked H p q A S
  second : ∀ i, X i → Take H p q A i → t i = q i
  first : ∀ i, X i → Take H q p A i → t i = p i
  paths : ∀ i j, X i → X j → From H p q i j → t i = p i ∨ t j = q j

theorem Compatible.clear (h : Compatible H p q A X t) :
    ∀ S, ¬Blocked H p q (pin A X t) S := by
  rintro S ⟨i,j,f,g,d⟩
  have w := d.path
  have split (u : W → Ink) (k) (e : ¬pin A X t k (u k)) :
      ¬A k (u k) ∨ (X k ∧ t k ≠ u k) := by
    refine or_iff_not_imp_left.mpr fun ok => ?_
    have a := not_not.mp ok
    constructor
    · exact by_contra fun m => e ⟨a,fun x => (m x).elim⟩
    exact fun r => e ⟨a,fun _ => r.symm⟩
  rcases split p i f with u|⟨x,u⟩ <;> rcases split q j g with v|⟨y,v⟩
  · exact h.local_ok S ⟨i,j,u,v,d⟩
  · exact v (h.second j y ⟨i,u,w⟩)
  · exact u (h.first i x ⟨j,v,reverse_path w⟩)
  exact (h.paths i j x y w).elim u v

theorem compatible_of_mix (ok : Vertex.Proper H r) (m : Mix p q r)
    (legal : ∀ i, A i (r i)) (hit : ∀ i, X i → r i = t i) :
    Compatible H p q A X t := by
  constructor
  · intro S b
    obtain ⟨j,_,u,v⟩ := b.witness ok legal
    exact (m j).elim u v
  · exact fun i x h => (hit i x).symm.trans (h.mandatory ok legal m)
  · exact fun i x h => (hit i x).symm.trans (h.mandatory ok legal (fun y => (m y).symm))
  intro i j x y w
  rw [← hit i x,← hit j y]
  exact or_iff_not_imp_left.mpr fun u => Push.forced ok m ((m i).resolve_left u) w

theorem pin_iff (a : Vertex.Proper H p) (b : Vertex.Proper H q) :
    Compatible H p q A X t ↔
      ∃ r, Vertex.Proper H r ∧ Mix p q r ∧ ∀ i, pin A X t i (r i) := by
  constructor
  · intro h
    exact ⟨_,least_proper a b,least_mix,least_ok h.clear⟩
  rintro ⟨r,k,m,e⟩
  exact compatible_of_mix k m (fun i => (e i).1) (fun i => (e i).2)

end
end FourColor.Augment.Local.Port.Dual.Moment.Weave
