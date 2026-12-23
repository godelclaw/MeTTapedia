import MettapediaFourColor.LocalPortMomentStar
import MettapediaFourColor.LocalPortShores

/-!
# An opening separates the neighbours on its two sides

Let h and v have the only colour conflict, with u and w on
either side of v in the rim at h. In an exterior class with no
finish, every pair of colours avoiding the conflict colour
separates u and w. Otherwise the complementary component at v
has no other rim vertex, and switching it finishes.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {h v u w y : W} {R : Data G}
  {p q : W → Ink} {a : Ink} {P : (W → Ink) → Prop}
local notation "H" => erase G (· = h)

theorem isolated_middle {k : ℕ} [NeZero k] {l j t : Fin k} (ne : j ≠ l)
    (ends : between l j l ↔ between l j (l + 1 + 1))
    (same : between l j (l + 1) ↔ between l j t) : t = l + 1 := by
  have gap := (between_step ne.symm l).mpr (.inl rfl)
  have f : ¬(between l j (l + 1) ↔ between l j (l+1+1)) :=
    fun s => gap (ends.trans s.symm)
  have eq := (between_step ne.symm (l+1)).mp f
  rcases eq with e|e
  · exact (gap (by rw [e])).elim
  subst j
  have split : (l+1).val = l.val+1 ∨ (l+1).val = 0 ∧ l.val+1 = k := by
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
    rcases lt_or_ge (l.val+1) k with x|x
    · exact .inl (Nat.mod_eq_of_lt x)
    have e : l.val + 1 = k := by omega
    exact .inr ⟨by rw [e,Nat.mod_self],e⟩
  unfold between at same
  omega

structure Sides (R : Data G) (h v u w : W) : Prop where
  left : G.Adj h u
  mid : G.Adj h v
  right : G.Adj h w
  before : G.Adj v u
  after : G.Adj v w
  rim : ∃ (k : ℕ) (_ : NeZero k) (z : Fin k → W) (l : Fin k),
    RimAt R h z ∧ Divides (erase G (· = h)) z ∧ z (l+1) = v ∧
    ((z l = u ∧ z (l+1+1) = w) ∨ (z l = w ∧ z (l+1+1) = u))

theorem Sides.reverse (b : Sides R h v u w) : Sides R h v w u := by
  obtain ⟨k,n,z,l,r,d,t,e⟩ := b.rim
  exact ⟨b.right,b.mid,b.left,b.after,b.before,k,n,z,l,r,d,t,e.symm⟩

theorem Sides.separate (b : Sides R h v u w) (st : Stable H P)
    (no : ∀ q, P q → ¬Vertex.Proper G q) (e : Defect G h v p) (keep : P p)
    (nz : a ≠ 0) (out : bit a (p u) ≠ bit a (p v)) :
    ¬(Vertex.chains H p a).Reachable u w := by
  intro link
  obtain ⟨k,n,z,l,r,d,t,ends⟩ := b.rim
  have other : bit a (p u) = bit a (p w) := by
    rcases Vertex.two_colours link with x|x
    · rw [x]
    rw [x,same_bit]
  have jump : Turn (p ∘ z) a l := by
    simp only [Turn,Function.comp_apply,t]
    rcases ends with ⟨s,_⟩|⟨s,_⟩
    · rwa [s]
    rwa [s,← other]
  obtain ⟨j,ne,_,cut⟩ := d p a l jump
  have together : between l j l ↔ between l j (l+1+1) := by
    apply cut.fixed
    rcases ends with ⟨s,f⟩|⟨s,f⟩ <;> rw [s,f]
    exacts [link,link.symm]
  let q := Vertex.flip H p a v
  have ok : Vertex.Proper H p := e.outside rfl (fun _ _ => rfl)
  have step : Vertex.Route H p q := .single ⟨a,nz,v,rfl⟩
  obtain ⟨i,hi⟩ := r.full st no ((st ok step).mpr keep) (Vertex.route_proper ok step) (p v)
  change q (z i) = p v at hi
  have change : (Vertex.chains H p a).Reachable v (z i) := by
    by_contra miss
    rw [show q (z i) = p (z i) from ite_eq_right miss] at hi
    have same := (e.2 (r.spoke i) (e.1.trans hi.symm)).resolve_right
      (fun c => b.mid.ne c.1)
    exact miss (same.2.symm ▸ Reachable.rfl)
  rw [← t] at change
  have atV := isolated_middle ne together (cut.fixed change)
  rw [atV,t] at hi
  simp only [q,Vertex.flip,ite_eq_left Reachable.rfl] at hi
  exact nz (add_left_cancel (hi.trans (add_zero _).symm))

end
end FourColor.Augment.Local.Port.Dual.Moment.Hinge
