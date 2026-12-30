import MettapediaFourColor.HexTurnPairs

/-!
# A second separated pair after any chosen contact
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Vertex.Exchange.Star.Double
open FourColor.Augment.Local.Port.Height.Flood
open FourColor.Augment.Local.Straight.Surround.Toll Fin.NatCast
variable {V : Type} {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  {p q : V} {z : Fin 8 → V}

open Finset
def Far (G : SimpleGraph V) (x y v : V) :=
  v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v

omit [G.LocallyFinite] in
theorem neighbour {D : V → Prop} {x y a b c i j k w : V} (h : Twin G D x y a b c i j k)
    (u : w ≠ x) (v : w ≠ y) (n : ¬ Far G x y w) :
    w = a ∨ w = b ∨ w = c ∨ w = i ∨ w = j ∨ w = k := by
  unfold Far at n
  rw [h.one,h.two] at n
  grind

/-- Keeping an arbitrary touching pair costs at most fourteen active sites.
At most six outside neighbours are lost directly. Each of these can
isolate at most one more active site, since three independent neighbours
cannot sit around a vertex of degree five. -/
theorem prune [Finite V] {S : Finset V} (geo : WheelGeometricDomain.Data R)
    (low : ∀ o ∈ S, G.degree o = 5) (live : Alive G S)
    (hs : p ∈ S) (ht : q ∈ S) (e : G.Adj p q) :
    ∃ U : Finset V, U ⊆ S ∧ (∀ w ∈ U, Far G p q w) ∧ Alive G U ∧ S.card ≤ U.card + 14 := by
  classical
  obtain ⟨z,h,rfl,rfl⟩ := read geo e (low p hs) (low q ht)
  let T := S.filter (Far G (z 0) (z 1))
  let U := T.filter fun v => (friends G T v).Nonempty
  have sub : T ⊆ S := filter_subset _ _
  have smaller : U ⊆ T := filter_subset _ _
  have far {w} (a : w ∈ T) := (mem_filter.mp a).2
  have keep : Alive G U := by
    intro w hw
    obtain ⟨v,hv⟩ := (mem_filter.mp hw).2
    obtain ⟨vT,wv⟩ := mem_friends.mp hv
    exact ⟨v,mem_friends.mpr ⟨mem_filter.mpr
      ⟨vT,w,mem_friends.mpr ⟨smaller hw,wv.symm⟩⟩,wv⟩⟩
  let rim := univ.image (z ∘ disk.rim)
  have size : rim.card ≤ 6 := by
    have := card_image_le (s := (univ : Finset (Fin 6))) (f := z ∘ disk.rim)
    simpa using this
  have cut {v} (m : v ∈ S \ T) (a : v ≠ z 0) (b : v ≠ z 1) : v ∈ rim := by
    have no : ¬ Far G (z 0) (z 1) v :=
      fun c => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,c⟩)
    rcases neighbour (row_twin geo h) a b no with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem_image.mpr ⟨(0 : Fin 6),mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨(2 : Fin 6),mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨(4 : Fin 6),mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨(3 : Fin 6),mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨(5 : Fin 6),mem_univ _,rfl⟩
    exact mem_image.mpr ⟨(1 : Fin 6),mem_univ _,rfl⟩
  have lost : (S \ T).card ≤ 8 := by
    have le : S \ T ⊆ insert (z 0) (insert (z 1) rim) := by
      intro v m
      simp only [mem_insert]
      by_cases a : v = z 0
      · exact .inl a
      by_cases b : v = z 1
      · exact .inr (.inl b)
      exact .inr (.inr (cut m a b))
    have := card_le_card le
    have := card_insert_le (z 0) (insert (z 1) rim)
    have := card_insert_le (z 1) rim
    omega
  have deleted {x y} (ax : x ∈ T \ U) (ys : y ∈ S) (xy : G.Adj x y) : y ∈ S \ T :=
    mem_sdiff.mpr ⟨ys,fun yT => (mem_sdiff.mp ax).2
      (mem_filter.mpr ⟨sdiff_subset ax,y,mem_friends.mpr ⟨yT,xy⟩⟩)⟩
  have find (x : V) (a : x ∈ T \ U) :
      ∃ v, v ∈ S \ T ∧ v ∈ rim ∧ G.Adj x v := by
    obtain ⟨v,hv⟩ := live (sub (sdiff_subset a))
    obtain ⟨vS,xv⟩ := mem_friends.mp hv
    have d := deleted a vS xv
    have r := far (sdiff_subset a)
    exact ⟨v,d,cut d (fun m => r.2.2.1 (m ▸ xv.symm)) (fun m => r.2.2.2 (m ▸ xv.symm)),xv⟩
  let _ : Nonempty V := ⟨z 0⟩
  choose! f hit using find
  have lonely : (T \ U).card ≤ 6 := by
    refine le_trans (card_le_card_of_injOn f (fun w a => (hit w a).2.1) ?_) size
    intro x hx y hy same
    have a := far (sdiff_subset hx)
    have b := far (sdiff_subset hy)
    have s := (hit x hx).1
    have near : G.Adj (z 0) (f x) ∨ G.Adj (z 1) (f x) := by
      by_contra! no
      have u : f x ≠ z 0 := fun t => a.2.2.1 (t ▸ (hit x hx).2.2.symm)
      have v : f x ≠ z 1 := fun t => a.2.2.2 (t ▸ (hit x hx).2.2.symm)
      exact (mem_sdiff.mp s).2 (mem_filter.mpr ⟨sdiff_subset s,u,v,no⟩)
    have crowded := on_five geo (low _ (sdiff_subset s))
    have xy : ¬ G.Adj x y :=
      fun e => (mem_sdiff.mp (deleted hx (sub (sdiff_subset hy)) e)).2 (sdiff_subset hy)
    have vx := (hit x hx).2.2.symm
    have vy := (show G.Adj (f x) y by rw [same]; exact (hit _ hy).2.2.symm)
    by_contra ne
    rcases near with r|r
    · exact (crowded r.symm vx vy a.1.symm b.1.symm ne).elim a.2.2.1
        (fun v => v.elim b.2.2.1 xy)
    exact (crowded r.symm vx vy a.2.1.symm b.2.1.symm ne).elim a.2.2.2
      (fun v => v.elim b.2.2.2 xy)
  refine ⟨U,smaller.trans sub,fun _ a => far (smaller a),keep,?_⟩
  have := card_sdiff_add_card_eq_card sub
  have := card_sdiff_add_card_eq_card smaller
  omega

end
end FourColor.HexTurn
