import MettapediaFourColor.LocalPortMomentRim

/-!
# An elementary packing bound from the five places on a rim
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

/-- Three independent neighbours would require six places. -/
def Crowded (G : SimpleGraph W) (x : W) :=
  ∀ ⦃u v w⦄, G.Adj x u → G.Adj x v → G.Adj x w → u ≠ v → u ≠ w → v ≠ w →
    G.Adj u v ∨ G.Adj u w ∨ G.Adj v w

theorem on_five [Finite W] [G.LocallyFinite] {R : Data G}
    (geo : WheelGeometricDomain.Data R) (size : G.degree x = 5) : Crowded G x := by
  intro u v w a b c e f g
  obtain ⟨r,h,rfl⟩ := RimAt.around geo size a
  obtain ⟨i,rfl⟩ := h.covers b
  obtain ⟨j,rfl⟩ := h.covers c
  have pair : ∀ i j : Fin 5, 0 ≠ i → 0 ≠ j → i ≠ j →
      0 + 1 = i ∨ i + 1 = 0 ∨ 0 + 1 = j ∨ j + 1 = 0 ∨ i + 1 = j ∨ j + 1 = i :=
    by decide
  have adj {s t : Fin 5} (link : s + 1 = t) : G.Adj (r s) (r t) :=
    link ▸ h.edge geo.triangular s
  rcases pair i j (fun p => e (congrArg r p)) (fun p => f (congrArg r p))
      (fun p => g (congrArg r p)) with p|p|p|p|p|p
  · exact .inl (adj p)
  · exact .inl (adj p).symm
  · exact .inr (.inl (adj p))
  · exact .inr (.inl (adj p).symm)
  · exact .inr (.inr (adj p))
  exact .inr (.inr (adj p).symm)

def friends (G : SimpleGraph W) (S : Finset W) (x : W) := S.filter (G.Adj x)

def Alive (G : SimpleGraph W) (S : Finset W) :=
  ∀ ⦃x⦄, x ∈ S → (friends G S x).Nonempty

theorem mem_friends : y ∈ friends G S x ↔ y ∈ S ∧ G.Adj x y := Finset.mem_filter

/-- After taking the least-degree vertex and one neighbour, at most
one other vertex loses all its neighbours. For a leaf use the
three-neighbour property. At larger degrees, two lost vertices
would each see both ends, contradicting least degree. -/
theorem trim (alive : Alive G S) (tight : ∀ x ∈ S, Crowded G x)
    (nonempty : S.Nonempty) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧
      ∃ U : Finset W, U ⊆ S ∧ x ∉ U ∧ y ∉ U ∧ Alive G U ∧ S.card ≤ U.card + 3 := by
  classical
  obtain ⟨x,hx,least⟩ := S.exists_min_image (fun z => (friends G S z).card) nonempty
  obtain ⟨y,hy⟩ := alive hx
  obtain ⟨my,e⟩ := mem_friends.mp hy
  let T := S \ {x,y}
  let U := T.filter fun z => (friends G T z).Nonempty
  have sub : T ⊆ S := Finset.sdiff_subset
  have u : U ⊆ T := Finset.filter_subset _ _
  have split {p} (a : p ∈ T) : p ≠ x ∧ p ≠ y := by simpa [T] using (Finset.mem_sdiff.mp a).2
  have stays : Alive G U := by
    intro p hp
    obtain ⟨q,hq⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨mq,f⟩ := mem_friends.mp hq
    exact ⟨q,mem_friends.mpr ⟨Finset.mem_filter.mpr
      ⟨mq,p,mem_friends.mpr ⟨u hp,f.symm⟩⟩,f⟩⟩
  have lost {p} (a : p ∈ T \ U) : friends G S p ⊆ {x,y} := by
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp a
    intro q hq
    obtain ⟨qS,pq⟩ := mem_friends.mp hq
    by_contra v
    exact n (Finset.mem_filter.mpr
      ⟨m,q,mem_friends.mpr ⟨Finset.mem_sdiff.mpr ⟨qS,v⟩,pq⟩⟩)
  refine ⟨x,hx,y,my,e,U,u.trans sub,fun h => (split (u h)).1 rfl,
    fun h => (split (u h)).2 rfl,stays,?_⟩
  have one : (T \ U).card ≤ 1 := by
    by_contra! h
    obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp h
    have mp := Finset.sdiff_subset hp
    have mq := Finset.sdiff_subset hq
    have cnt : ({x,y} : Finset W).card = 2 := by simp [e.ne]
    have bound := (least p (sub mp)).trans (Finset.card_le_card (lost hp))
    by_cases small : (friends G S x).card ≤ 1
    · have solo {z} (a : z ∈ T) : ¬G.Adj x z := by
        intro f
        exact (split a).2 (Finset.card_le_one.mp small _ (mem_friends.mpr ⟨sub a,f⟩) _ hy)
      have toY {z} (a : z ∈ T \ U) : G.Adj y z := by
        have m := Finset.sdiff_subset a
        obtain ⟨v,hv⟩ := alive (sub m)
        have f := (mem_friends.mp hv).2.symm
        rcases Finset.mem_insert.mp (lost a hv) with rfl|b
        · exact (solo m f).elim
        rwa [Finset.mem_singleton.mp b] at f
      have dead : ¬G.Adj p q := by
        intro f
        have g := lost hp (mem_friends.mpr ⟨sub mq,f⟩)
        simp [(split mq).1,(split mq).2] at g
      exact (tight _ my e.symm (toY hp) (toY hq) (split mp).1.symm (split mq).1.symm ne).elim
        (solo mp) (fun v => v.elim (solo mq) dead)
    have toX {z} (a : z ∈ T \ U) : z ∈ friends G S x := by
      have m := sub (Finset.sdiff_subset a)
      have eq := Finset.eq_of_subset_of_card_le (lost a)
        (show ({x,y} : Finset W).card ≤ _ from le_trans (by omega) (least z m))
      have f : x ∈ friends G S z := by rw [eq]; simp
      exact mem_friends.mpr ⟨m,(mem_friends.mp f).2.symm⟩
    have many : ({p,q,y} : Finset W) ⊆ friends G S x := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨toX hp,toX hq,hy⟩
    have large : ({p,q,y} : Finset W).card = 3 := by simp [ne,(split mp).2,(split mq).2]
    have := Finset.card_le_card many
    omega
  have eq := Finset.card_sdiff_add_card_eq_card u
  have lim : ({x,y} : Finset W).card = 2 := by simp [e.ne]
  have low : S.card - 2 ≤ T.card := by rw [← lim]; exact Finset.le_card_sdiff ({x,y} : Finset W) S
  omega

end

end FourColor.Augment.Local.Straight.Surround.Toll
