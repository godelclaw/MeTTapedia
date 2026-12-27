import MettapediaFourColor.LocalPortHeightRemote

/-!
# Enough disjoint routes make the joint assignment possible

The paths do not carry a predetermined colour. Only edge-disjointness
and their ends are used. Several paths may leave one pinned vertex.
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Fence
open Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → F2} {a : F2}
  {i j : V} {S R : Finset V}

structure Bundle (G : SimpleGraph V) (p : V → F2) (n : ℕ) where
  start : Fin n → V
  stop : Fin n → V
  left : ∀ i, start i ∈ pins G p 0
  right : ∀ i, stop i ∈ pins G p 1
  line : Fin n → SimpleGraph V
  within : ∀ i, line i ≤ G
  reach : ∀ i, (line i).Reachable (start i) (stop i)
  apart : ∀ i j x y, (line i).Adj x y → (line j).Adj x y → i = j

variable [DecidableEq V] [DecidableRel G.Adj] {n : ℕ}

theorem crosses {H : SimpleGraph V} (sub : H ≤ G) (r : H.Reachable i j)
    (u : i ∈ R) (v : j ∉ R) :
    ∃ d ∈ exits G R, H.Adj d.fst d.snd := by
  by_contra b
  apply v
  clear v
  rw [reachable_iff_reflTransGen] at r
  induction r with
  | refl => exact u
  | @tail x y _ e ih =>
    by_contra t
    exact b ⟨⟨(x,y),sub e⟩,mem_exits.mpr ⟨ih,t⟩,e⟩

theorem Bundle.width (b : Bundle G p n) (w : Wall G p a R) : n ≤ cost G R := by
  have event (i) : ∃ d ∈ exits G R, (b.line i).Adj d.fst d.snd := by
    obtain ⟨s,u⟩ := pin_iff.mp (b.left i)
    obtain ⟨t,v⟩ := pin_iff.mp (b.right i)
    rcases (show ∀ x : F2, x = 0 ∨ x = 1 by decide +kernel) a with rfl|rfl
    · exact crosses (b.within i) (b.reach i) ((w.fixed _ u).mpr s)
        (fun z => one_ne_zero (t.symm.trans ((w.fixed _ v).mp z)))
    exact crosses (b.within i) (b.reach i).symm ((w.fixed _ v).mpr t)
      (fun z => zero_ne_one (s.symm.trans ((w.fixed _ u).mp z)))
  choose d member hit using event
  have ne : Function.Injective d := by
    intro i j h
    exact b.apart i j _ _ (hit i) (h.symm ▸ hit j)
  have := Finset.card_le_card_of_injOn d (fun i (_ : i ∈ Finset.univ) => member i)
    ne.injOn
  simpa only [Finset.card_univ,Fintype.card_fin,cost] using this

theorem Bundle.fill (b : Bundle G p n) (g : Geometry G) (h : Good G p)
    (room : ∀ a, 2 * (pins G p a).card ≤ n + 2) : Wide G p := by
  by_contra z
  obtain ⟨a,R,w,k⟩ := blocked g h (mt (wide_iff g h).mpr z)
  have := room a
  have bound := b.width w
  omega

theorem Bundle.gain (b : Bundle G p n) (g : Geometry G) (h : Good G p)
    (room : ∀ a, 2 * (pins G p a).card ≤ n + 2)
    {q : V → F2} {D : Finset V} (u : Narrow G q D) : ∃ t, Better G q t :=
  gain_of_tait g u (colour g h (b.fill g h room))

end Fence

end
end FourColor.Augment.Local.Port.Height
