import MettapediaFourColor.LocalPatch

/-!
# Separated openings share one matching and one sign witness

Each radius-four neighbourhood retains every incident matching decision
until its own turn. Consequently any order works, and every actual step
uses at most seven edits and gains at least one pair.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G M N : SimpleGraph V} [DecidableRel G.Adj]
  {p q : V → F2} {c : V}

theorem use_opening (g : Geometry G) (s : State G M q) (h : Near G c (req G p) M p q)
    (ready : Opening G (req G p) c) : ∃ B r, Patch G c M B q r := by
  rcases ready with ⟨i,j,d,a,b,e⟩|t
  · obtain ⟨B,k⟩ := patch_edge g s e (h.free (d.trans (by decide)) a)
      (h.free (next_dist g d e) b) d
    exact ⟨_,_,k⟩
  obtain ⟨b⟩ := t
  have one (i) : G.dist c (b.mid i) ≤ 1 :=
    (dist_eq_one_iff_adj.mpr ((b.atHub _).mpr ⟨i,rfl⟩)).le
  have two (i) : G.dist c (b.mate i) ≤ 2 := next_dist g (one i) (b.old i).1
  have tip (i) : G.dist c (b.tip i) ≤ 2 :=
    next_dist g (one i) ((b.atMid i _).mpr (.inr (.inl rfl)))
  let z : Star G M c (Fin 3) := {
    mid := b.mid
    tip := b.tip
    mate := b.mate
    hub := h.free (by simp) b.hub
    mid_inj := b.mid_inj
    tip_inj := b.tip_inj
    atHub := b.atHub
    atMid := b.atMid
    tip_free := fun i => h.free ((tip i).trans (by decide)) (b.tip_free i)
    outside := b.outside
    old := fun i => (h.adj _ ((one i).trans (by decide)) _).mp (b.old i)
    disjoint := b.disjoint
    exit := by
      obtain ⟨i,w,e,f,o⟩ := b.exit
      exact ⟨i,w,e,h.free ((next_dist g (two i) e).trans (by decide)) f,o⟩ }
  exact patch_star g s z fun i =>
    (h.sign _ ((one i).trans (by decide))).symm.trans
      ((b.old i).2.trans (h.sign _ ((two i).trans (by decide))))

def Separated (G : SimpleGraph V) (S : Finset V) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 8 < G.dist i j

omit [DecidableRel G.Adj] [Fintype V] in
theorem Near.trans {T : SimpleGraph V} {r : V → F2}
    (h : Near G c M N p q) (k : Near G c N T q r) : Near G c M T p r :=
  ⟨fun i d j => (h.adj i d j).trans (k.adj i d j),fun i d => (h.sign i d).trans (k.sign i d)⟩

theorem Patch.away (g : Geometry G) (h : Patch G c M N p q)
    {i : V} (d : 8 < G.dist c i) : Near G i M N p q := by
  have far (x) (k : G.dist i x ≤ 4) : ¬G.dist c x ≤ 4 := by
    have := g.conn.dist_triangle (u := c) (v := x) (w := i)
    rw [dist_comm (u := x) (v := i)] at this
    omega
  exact ⟨fun x k y =>
    ⟨fun a => Classical.byContradiction fun b => far x k (h.support x y (.inl ⟨a,b⟩)),
      fun a => Classical.byContradiction fun b => far x k (h.support x y (.inr ⟨a,b⟩))⟩,
    fun x k => Classical.byContradiction fun n => far x k (h.signs x n)⟩

def Strict (G : SimpleGraph V) (a b : Actual G) :=
  ∃ x, Patch G x a.val.1 b.val.1 a.val.2 b.val.2

theorem pack (g : Geometry G) (h : Peak G p) (S : Finset V)
    (sep : Separated G S) (f : ∀ i ∈ S, Free (req G p) i) :
    ∃ b : Actual G, Relation.ReflTransGen (Strict G)
      ⟨(_,p),base (Peak.stable g h)⟩ b ∧
        rank b.val.1 + 2 * S.card ≤ rank (req G p) ∧
        ∀ i, (∀ j ∈ S, 8 < G.dist j i) → Near G i (req G p) b.val.1 p b.val.2 := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨_,.refl,by simp only [Finset.card_empty,Nat.mul_zero,Nat.add_zero]; exact le_rfl,
      fun _ _ => ⟨fun _ _ _ => Iff.rfl,fun _ _ => rfl⟩⟩
  | @insert c S hc ih =>
    have inc : S ⊆ insert c S := Finset.subset_insert _ _
    have c0 := Finset.mem_insert_self c S
    obtain ⟨b,w,k,o⟩ := ih (fun i a j e => sep i (inc a) j (inc e)) (fun i a => f i (inc a))
    have intact := o c fun j a => sep j (inc a) c c0 (by rintro rfl; contradiction)
    obtain ⟨B,r,d⟩ := use_opening g b.property intact (Peak.opening g h (f _ c0))
    let t : Actual G := ⟨(B,r),d.state⟩
    refine ⟨t,.tail w ⟨c,d⟩,?_,?_⟩
    · change rank B + _ ≤ _
      rw [Finset.card_insert_of_notMem hc]
      have := d.gain
      omega
    intro i a
    exact (o i fun j e => a j (inc e)).trans (d.away g (a c c0))

end
end FourColor.Augment.Local
