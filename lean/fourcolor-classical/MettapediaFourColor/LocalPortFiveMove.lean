import MettapediaFourColor.LocalPortFiveSend

/-!
# Move a hole past a vertex with at most three neighbours outside the selection

The whole selection is kept open for the exchange relation. During a
move we can first work with every other restored centre still present.
The equal flanks then give a free colour upon reopening only the
selected neighbours of the intermediate vertex.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

theorem spare (v : Finset W) (small : v.card ≤ 3) {a b : W}
    (ha : a ∈ v) (hb : b ∈ v) (diff : a ≠ b) (tie : q a = q b) (c : Ink) :
    ∃ k, k ≠ c ∧ ∀ z ∈ v, q z ≠ k := by
  classical
  let colors := (Finset.univ : Finset Ink).erase c
  have size : colors.card = 3 := by
    unfold colors
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide +kernel
  by_contra! no
  have sub : colors ⊆ (v.erase a).image q := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := no i (Finset.mem_erase.mp hi).1
    by_cases za : z = a
    · subst z
      exact Finset.mem_image.mpr ⟨b,Finset.mem_erase.mpr ⟨diff.symm,hb⟩,tie.symm⟩
    exact Finset.mem_image.mpr ⟨z,Finset.mem_erase.mpr ⟨za,hz⟩,rfl⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [size,Finset.card_erase_of_mem ha] at bound
  omega

variable [DecidableEq W]

theorem after_change (ok : Vertex.Proper G q) {k : Ink} (free : ∀ ⦃v⦄, G.Adj h v → q v ≠ k) :
    Vertex.Proper G (Function.update q h k) :=
  Vertex.route_proper ok (recolour free)

theorem replace {z : Fin 5 → W} (rim : RimAt R x z) (m : x ∈ t)
    (ok : Vertex.Proper (erase G (· ∈ t)) q) (tie : q (z 0) = q (z 2))
    (before : Full (q ∘ z)) (mid : z 1 = h) {k : Ink}
    (ne : k ≠ q h) (free : ∀ ⦃v⦄, (erase G (· ∈ t)).Adj h v → q v ≠ k) :
    ∃ w, Vertex.Route (erase G (· ∈ t)) q w ∧
      Vertex.Proper (erase G (· ∈ t.erase x)) w := by
  have miss : ¬Full (Function.update q h k ∘ z) := by
    intro full
    rw [← mid] at full ne
    exact ne (fixed_tip z rim.dist tie before full).symm
  unfold Full at miss
  push Not at miss
  obtain ⟨c,absent⟩ := miss
  have fresh : ∀ ⦃i⦄, i ∉ t → G.Adj x i → Function.update q h k i ≠ c := by
    intro i _ e
    obtain ⟨j,rfl⟩ := rim.covers e
    exact absent j
  exact ⟨_,(recolour free).trans (isolated m _ c),fill_free (after_change ok free) c fresh⟩

variable [G.LocallyFinite] [Finite W]

def near (G : SimpleGraph W) (h : W) (s : Finset W) := s.filter (G.Adj h)

omit [Finite W] in
theorem outside_card (l : G.degree h ≤ holesAt G s h + 3) :
    (G.neighborFinset h \ s).card ≤ 3 := by
  have eq : G.neighborFinset h ∩ s = near G h s := by
    ext z
    simp [near,and_comm]
  have sub := Finset.card_sdiff_add_card_inter (G.neighborFinset h) s
  rw [eq,card_neighborFinset_eq_degree] at sub
  change G.degree h ≤ (near G h s).card + 3 at l
  omega

theorem Best.pass (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ j ∈ t, G.degree j = 5) (away : ∀ i ∈ s, ¬G.Adj x i)
    (m : x ∈ t) (e : G.Adj h x) (small : G.degree h ≤ holesAt G s h + 3) :
    let a := t ∪ near G h s
    ∃ w, Vertex.Route (erase G (· ∈ s)) q w ∧
      Vertex.Proper (erase G (· ∈ a.erase x)) w := by
  intro a
  have st : t ⊆ a := Finset.subset_union_left
  have sa : a ⊆ s := Finset.union_subset b.sub (Finset.filter_subset _ _)
  let : NeZero (G.degree h) := ⟨((G.degree_pos_iff_exists_adj h).mpr ⟨_,e⟩).ne'⟩
  obtain ⟨l,r,hx⟩ := RimAt.around d.geo (k := G.degree h) rfl e
  obtain ⟨z,ft,read⟩ := coordinate d r five (b.separate_at_minimum d five)
  have e0 : l (-1 + 1) = x := by rw [neg_add_cancel,hx]
  have mm := read (-1) (by rw [e0]; exact m)
  rw [e0] at mm
  obtain ⟨v,_,walk,ok,ties⟩ := b.choose ft d
  have tie := ties _ m
  have safe (i : Fin 5) : z x i ∉ s :=
    fun n => away _ n ((ft.rim x m).spoke i)
  have left : z x 0 ∈ G.neighborFinset h \ s :=
    Finset.mem_sdiff.mpr ⟨by rw [mem_neighborFinset,mm.1];exact r.spoke _,safe 0⟩
  have right : z x 2 ∈ G.neighborFinset h \ s :=
    Finset.mem_sdiff.mpr ⟨by rw [mem_neighborFinset,mm.2.2];exact r.spoke _,safe 2⟩
  obtain ⟨k,ne,free⟩ := spare _ (outside_card small) left right
    (fun eq => (show (0 : Fin 5) ≠ 2 by decide) ((ft.rim x m).dist eq)) tie (v h)
  have openAt : ∀ ⦃j⦄, (erase G (· ∈ a)).Adj h j → v j ≠ k := by
    intro j ej
    exact free j (Finset.mem_sdiff.mpr ⟨by rw [mem_neighborFinset];exact ej.2.2,
      fun mj => ej.2.1 (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨mj,ej.2.2⟩)))⟩)
  have va := reopen st ok
  obtain ⟨w,mv,wok⟩ := replace (ft.rim x m) (st m) va tie
    (ft.blocked b.ok b.stop _ m walk) mm.2.1 ne openAt
  exact ⟨w,(reopen_route b.sub b.ok walk).trans (reopen_route sa va mv),wok⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
