import MettapediaFourColor.LocalPortSeamRoom

/-!
# The two leads of a given bit

A distant reverse change joins two distinct positions through the
old bit graph. Their paths through the unchanged part lie in
separate components. This gives the extra position beyond the
three supplied by the terminals.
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

variable {n : ℕ} [NeZero n] {v : Fin n → W} {l m : Fin n}

def Remote (H : SimpleGraph W) (b c : W → F2) (x y : W) :=
  y ≠ x ∧ b y ≠ c y ∧ ¬ H.Adj x y

theorem swap_remote (far : Remote H b c x y) : Remote H c b x y :=
  ⟨far.1,far.2.1.symm,far.2.2⟩

abbrev pool (v : Fin n → W) (b c : W → F2) (a : Bool) := slots v c b (!a)

structure Leads (H : SimpleGraph W) (v : Fin n → W) (b c : W → F2) (a : Bool)
    (y : W) (l m : Fin n) : Prop where
  first : l ∈ pool v b c a
  second : m ∈ pool v b c a
  one : Cable H b c (v l) y
  two : Cable H b c (v m) y
  different : ¬ (Common H b c).Reachable (v l) (v m)
  same : (graph H b).Reachable (v l) (v m)

theorem leads (h : Pivot H z a b c x) (use : Drive H b c) (wheel : Wheel H x v)
    (far : Remote H b c x y) : ∃ l m, Leads H v b c a y l m := by
  obtain ⟨p,hp⟩ := h.before.1
  obtain ⟨q,hq⟩ := h.after.1
  obtain ⟨u,w,xu,xw,bu,cu,bw,cw,no,agree,first,second⟩ :=
    pair h use hp hq far.1 far.2.1 far.2.2
  obtain ⟨l,rfl⟩ := wheel.cover _ xu
  obtain ⟨m,rfl⟩ := wheel.cover _ xw
  refine ⟨l,m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,cu,bu⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,cw,bw⟩,first,second,?_,?_⟩
  · intro path
    exact no ((show ∀ x y u v : Ink, u = v → x + y = u + v → x = y by decide +kernel)
      _ _ _ _ agree (Bend.phase hp hq path))
  have by' := (bits a (b y)).resolve_left fun e =>
    far.2.1 (e.trans (h.stay _ far.1 e).symm)
  have link {i} (e : Cable H b c i y) (tag : b i = code (!a)) :
      (graph H b).Reachable i y := by
    obtain ⟨t,path,adj⟩ := e
    have r := path.mono (show Common H b c ≤ graph H b from inf_le_left)
    exact r.trans (Adj.reachable ⟨adj,(mono r).symm.trans (tag.trans by'.symm)⟩)
  exact (link first bu).trans (link second bw).symm

omit [NeZero n] in
theorem same_place (path : (graph H b).Reachable (v l) (v m)) :
    place H b v l = place H b v m := by
  funext u
  exact propext ⟨path.symm.trans,path.trans⟩

theorem room (h : Pivot H z a b c x) (ring : Divides H z) (wheel : Wheel H x v)
    (t : Leads H v b c a y l m) :
    4 ≤ (pool v b c a).card ∧ ((pool v b c a).card ≤ 4 →
      ∀ i ∈ pool v b c a, ∀ j ∈ pool v b c a, i ≠ j →
        (graph H b).Reachable (v i) (v j) → (i = l ∧ j = m) ∨ (i = m ∧ j = l)) := by
  classical
  have ne : l ≠ m := fun e => t.different (e ▸ Reachable.rfl)
  have bill := allowance (places h.rev ring wheel) t.first t.second ne (same_place t.same)
  exact ⟨bill.1,fun limit i hi j hj neq path =>
    bill.2 limit i hi j hj neq (same_place path)⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
