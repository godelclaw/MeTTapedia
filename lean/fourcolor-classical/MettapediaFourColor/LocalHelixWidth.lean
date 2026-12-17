import MettapediaFourColor.LocalHelixMesh

/-! # Why fixed bag size cannot explain these colourings

Use the row and column crosses of a grid, the standard grid bramble
argument. Order the bags by ancestry, with the root first. Every
vertex has a highest occurrence. The highest occurrences for any
connected region lie below a common one belonging to the region.
The deepest such choice among the crosses meets every cross. -/
namespace FourColor.Augment.Local.Helix
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {n d l r s : ℕ}

variable {W B : Type} {H : SimpleGraph W} {k : ℕ}

theorem Mesh.hits (z : Mesh H k) (s : Finset W)
    (h : ∀ p, ∃ v, z.cross p v ∧ v ∈ s) : k ≤ s.card := by
  classical
  by_cases a : ∀ i, ∃ j, z.node (i,j) ∈ s
  · choose r hr using a
    have e : Function.Injective (fun i => z.node (i,r i)) :=
      fun _ _ e => congrArg Prod.fst (z.unique e)
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ)
      (t := s) (fun i => z.node (i,r i)) (fun i _ => hr i) e.injOn
  obtain ⟨i,u⟩ := not_forall.mp a
  have b (j : Fin k) : ∃ t, z.node (t,j) ∈ s := by
    obtain ⟨_,⟨⟨x,y⟩,r,rfl⟩,m⟩ := h (i,j)
    change x = i ∨ y = j at r
    rcases r with rfl|rfl
    · exact (u ⟨_,m⟩).elim
    exact ⟨_,m⟩
  choose r hr using b
  have e : Function.Injective (fun j => z.node (r j,j)) :=
    fun _ _ e => congrArg Prod.snd (z.unique e)
  simpa using Finset.card_le_card_of_injOn (s := Finset.univ)
    (t := s) (fun j => z.node (r j,j)) (fun j _ => hr j) e.injOn

/-- Rooted tree decomposition. The interval field records the running
intersection condition between a vertex's first bag and any later one. -/
structure Bags (H : SimpleGraph W) (B : Type) [PartialOrder B] where
  bag : B → Finset W
  depth : B → ℕ
  deeper : StrictMono depth
  branch : ∀ {a b t : B}, a ≤ t → b ≤ t → a ≤ b ∨ b ≤ a
  top : W → B
  mem : ∀ i, i ∈ bag (top i)
  above : ∀ {i a}, i ∈ bag a → top i ≤ a
  interval : ∀ {i u t}, top i ≤ u → u ≤ t → i ∈ bag t → i ∈ bag u
  edge : ∀ {i j}, H.Adj i j → ∃ t, i ∈ bag t ∧ j ∈ bag t

variable [PartialOrder B] (b : Bags H B)

theorem Bags.crossing {x y : W} {p : B} (a : H.Adj x y)
    (u : p ≤ b.top x) (v : ¬ p ≤ b.top y) :
    y ∈ b.bag p ∧ b.depth (b.top y) < b.depth p := by
  obtain ⟨t,i,j⟩ := b.edge a
  have f := u.trans (b.above i)
  have g := (b.branch f (b.above j)).resolve_left v
  exact ⟨b.interval g f j, b.deeper (lt_of_le_not_ge g v)⟩

theorem Bags.width [Finite W] (z : Mesh H k) (pos : 0 < k) :
    ∃ t, k ≤ (b.bag t).card := by
  classical
  let _ := Fintype.ofFinite W
  have pick (p : Fin k × Fin k) : ∃ w, z.cross p w ∧
      ∀ v, z.cross p v → b.depth (b.top w) ≤ b.depth (b.top v) := by
    obtain ⟨v,h,_⟩ := z.common p p
    have a : (Finset.univ.filter (z.cross p)).Nonempty := ⟨v,by simpa⟩
    obtain ⟨w,m,e⟩ := Finset.exists_min_image _ (fun x => b.depth (b.top x)) a
    exact ⟨w,(Finset.mem_filter.mp m).2,fun i u => e i (by simpa)⟩
  choose w hw low using pick
  let i : Fin k := ⟨0,pos⟩
  obtain ⟨p,_,deep⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k × Fin k))
    (fun p => b.depth (b.top (w p))) ⟨(i,i),Finset.mem_univ _⟩
  let t := b.top (w p)
  let f := fun x => t ≤ b.top x
  have all (x) (a : z.cross p x) : f x := by
    have move {y u} (m : z.cross p u) (e : H.Adj y u) (g : f y) : f u :=
      Classical.byContradiction fun h => (low p u m).not_gt (b.crossing e g h).2
    exact (z.solid p f (fun _ _ l r e => ⟨move r e,move l e.symm⟩) (hw p) a).mp le_rfl
  refine ⟨t,z.hits _ fun q => ?_⟩
  obtain ⟨x,u,v⟩ := z.common p q
  by_contra! no
  have walk {y a} (l : z.cross q a) (e : H.Adj y a) (g : f y) : f a :=
    Classical.byContradiction fun h => no a l (b.crossing e g h).1
  have l : t ≤ b.top (w q) :=
    (z.solid q f (fun _ _ i j e => ⟨walk j e,walk i e.symm⟩) v (hw q)).mp (all x u)
  have eq := l.eq_or_lt.resolve_right fun h => (deep q (Finset.mem_univ _)).not_gt (b.deeper h)
  exact no _ (hw q) (eq.symm ▸ b.mem _)

theorem wide (L : Arm → Stair n d) (hd : 2 ≤ d) (h : d * d ≤ n) :
    (graph L).Colorable 4 ∧
      ∀ (T : Type) [PartialOrder T] (t : Bags (graph L) T), ∃ i, d ≤ (t.bag i).card :=
  ⟨coloured L hd, fun _ _ t => t.width (mesh L h) (by omega)⟩

end FourColor.Augment.Local.Helix
