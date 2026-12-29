import MettapediaFourColor.LocalPortResponseExchange

/-!
# A second closing move at a neighbouring six

Take a six u between a terminal five x of the row and a far five v.
Suppose the triangle across uv from the hub has a five b at its tip.
The pair v,b forces a precise count on the edge to the hub. This
exceeds the upper bound from the seven, unless its whole row is empty.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Opposite.Response
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
open Triple (Blocked Rows Bend Atlas Thin)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {G : SimpleGraph W} {R : Data G} {h u v b x : W} {J Y : Fin 7 → W}
  {p : W → Ink} {P : (W → Ink) → Prop} {S : W → Prop} [G.LocallyFinite]

section
variable [Fintype W] [DecidableEq W] (d : Blocked R S P)
include d

private theorem join_fives (v5 : Thin G S v) (b5 : Thin G S b)
    (uv : G.Adj u v) (ub : G.Adj u b) (vb : G.Adj v b) :
    count P G u v = count P G u b := by
  rw [symmetric _ _ u v,d.pentagon v5.free v5.degree uv.symm vb,
    symmetric _ _ v b,d.pentagon b5.free b5.degree vb.symm ub.symm,symmetric _ _ u b]

theorem turn_six (su : S u) (six : G.degree u = 6)
    (v5 : Thin G S v) (b5 : Thin G S b) (vb : G.Adj v b)
    (c : Bend R u x h v b ∨ Bend R u b v h x) :
    2 * count P G u h + count P G u x = 4 * count P G u v := by
  rcases c with c|c
  · obtain ⟨r,k,rfl,rfl,rfl,rfl⟩ := c.read d.atlas.geo six
    have e := join_fives d v5 b5 (k.spoke 2) (k.spoke 3) vb
    have a := d.balance su k
    have z : count P G u (r 1) + count P G u (r 4) = 3 * count P G u (r 2) :=
      d.flanks su (k.add 2) v5.free b5.free v5.degree b5.degree
    omega
  obtain ⟨r,k,rfl,rfl,rfl,rfl⟩ := c.read d.atlas.geo six
  have e := join_fives d v5 b5 (k.spoke 1) (k.spoke 0) vb
  have a : count P G u (r 2) + count P G u (r 3) =
      count P G u (r 5) + count P G u (r 0) := d.balance su (k.add 2)
  have z := d.flanks su k b5.free v5.free b5.degree v5.degree
  omega

private theorem outer_count (su : S u) (six : G.degree u = 6)
    (v5 : Thin G S v) (b5 : Thin G S b) (x5 : Thin G S x)
    (hx : G.Adj h x) (ux : G.Adj u x) (hv : G.Adj h v) (uv : G.Adj u v)
    (vb : G.Adj v b) (c : Bend R u x h v b ∨ Bend R u b v h x) :
    2 * count P G h u + count P G h x = 4 * count P G h v := by
  have w := turn_six d su six v5 b5 vb c
  rw [symmetric _ _ u h,symmetric _ _ u x,d.pentagon x5.free x5.degree ux.symm hx.symm,
    symmetric _ _ x h,symmetric _ _ u v,d.pentagon v5.free v5.degree uv.symm hv.symm,
    symmetric _ _ v h] at w
  exact w

/-- Either orientation of the same closing move. -/
def remote (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) (J Y : Fin 7 → W) :=
  (S (J 3) ∧ G.degree (J 3) = 6 ∧ Thin G S (J 4) ∧ Thin G S (Y 4)) ∨
  (S (J 6) ∧ G.degree (J 6) = 6 ∧ Thin G S (J 5) ∧ Thin G S (Y 6))

theorem empty (cuts : Cuts R) (f : Triple.Turn R S h J Y)
    (first : ∀ i : Fin 7, i.val < 3 → G.degree (J i) = 5) (close : remote G S J Y) :
    ¬ 0 < count P G h (J 1) := by
  let w := f.row.wheel
  have tip (i : Fin 7) (k : i.val < 3) : Thin G S (J i) := ⟨f.run i k,first i k⟩
  have z := profile cuts d f
  have tri := d.atlas.geo.triangular
  have out (i : Fin 7) : Y i ≠ h := fun g => w.outer i (.inl g)
  rcases close with ⟨su,six,v5,b5⟩|⟨su,six,v5,b5⟩
  · have c := f.before tri
    have ub := (w.link 3 4).mpr (.inl rfl)
    have vb := (w.link 4 4).mpr (.inr rfl)
    have t : Corner R (J 3) (Y 4) (J 4) :=
      (d.atlas.geo.triangle_facial _ _ _ ub vb.symm (w.next 3).symm).resolve_right
        (fun g => out 4 (corner_right_unique g c.stop))
    have r := outer_count d su six v5 b5 (tip 2 (by decide)) (w.spoke 2) (w.next 2).symm
      (w.spoke 4) (w.next 3) vb (.inl ⟨c.middle,c.stop,t⟩)
    have a := z.range 3
    have l := z.low
    have e := z.right
    omega
  have c := f.after tri
  have ub := (w.link 6 6).mpr (.inr rfl)
  have vb := (w.link 5 6).mpr (.inl rfl)
  have t : Corner R (J 6) (J 5) (Y 6) :=
    (d.atlas.geo.triangle_facial _ _ _ (w.next 5).symm vb ub.symm).resolve_right
      (fun g => out 6 (corner_left_unique g c.start))
  have r := outer_count d su six v5 b5 (tip 0 (by decide)) (w.spoke 0) (w.next 6)
    (w.spoke 5) (w.next 5).symm vb (.inr ⟨t,c.start,c.middle⟩)
  have a := z.range 6
  have l := z.low
  have e := z.left
  have g := z.outside
  omega

end

end
end FourColor.Augment.Local.Port.Dual.Moment.Opposite.Response
