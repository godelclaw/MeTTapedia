import MettapediaFourColor.MinimumRegionGeometry

/-!
# Shortest corridors in a minimum terminal region

An unbranched terminal-free part of the supplied tree cannot be shortened
through the ambient graph. The replacement retains every other region
vertex and connects them by an actual ambient walk.
-/
namespace FourColor.MinimumCorridorGeometry
open SimpleGraph TerminalTreeSupply MinimumRegionCore
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A degree-two internal path vertex has no neighbour off that path. -/
lemma internal_neighbours (T : SimpleGraph V) {a b : V} (p : T.Walk a b)
    (path : p.IsPath) (v : V) (member : v ∈ p.support)
    (va : v ≠ a) (vb : v ≠ b) (degree : T.degree v = 2) :
    ∀ w, T.Adj v w → w ∈ p.support := by
  obtain ⟨i,same,hi⟩ := Walk.mem_support_iff_exists_getVert.mp member
  have positive : i ≠ 0 := by
    intro zero
    subst i
    exact va (by simpa using same.symm)
  have below : i < p.length := by
    by_contra high
    have sameEnd : p.getVert i = b := p.getVert_of_length_le (by omega)
    exact vb (same.symm.trans sameEnd)
  have first := p.toSubgraph_adj_getVert (show i-1 < p.length by omega)
  have second := p.toSubgraph_adj_getVert below
  have index : i-1+1 = i := by omega
  rw [index,same] at first
  rw [same] at second
  have different : p.getVert (i-1) ≠ p.getVert (i+1) := by
    intro equal
    have := path.getVert_injOn (by simp; omega) (by simp; omega) equal
    omega
  intro w edge
  rcases degree_two_neighbours T v _ _ degree (p.toSubgraph.adj_sub first).symm
      (p.toSubgraph.adj_sub second)
      different w edge with rfl | rfl
  · exact p.getVert_mem_support _
  · exact p.getVert_mem_support _

/-- Deleting a corridor leaves every retained vertex connected to one of
its two actual ends. This does not assume two connected shores. -/
lemma reaches_end (T : SimpleGraph V) (connected : T.Connected)
    (I : Finset V) (a b : V) (aliveA : a ∉ I) (aliveB : b ∉ I)
    (boundary : ∀ u ∈ I, ∀ v, v ∉ I → T.Adj u v → v = a ∨ v = b) :
    ∀ v : ↥((I : Set V)ᶜ),
      (T.induce ((I : Set V)ᶜ)).Reachable v ⟨a,aliveA⟩ ∨
      (T.induce ((I : Set V)ᶜ)).Reachable v ⟨b,aliveB⟩ := by
  have follow {x y : V} (p : T.Walk x y) : y = a → ∀ live : x ∉ I,
      (T.induce ((I : Set V)ᶜ)).Reachable ⟨x,live⟩ ⟨a,aliveA⟩ ∨
      (T.induce ((I : Set V)ᶜ)).Reachable ⟨x,live⟩ ⟨b,aliveB⟩ := by
    induction p with
    | nil => intro same live; subst same; exact Or.inl (.refl _)
    | @cons x y z edge tail ih =>
      intro finish live
      by_cases next : y ∈ I
      · rcases boundary y next x live edge.symm with rfl | rfl
        · exact Or.inl (.refl _)
        · exact Or.inr (.refl _)
      · have step : (T.induce ((I : Set V)ᶜ)).Adj ⟨x,live⟩ ⟨y,next⟩ := edge
        rcases ih finish next with left | right
        · exact Or.inl (step.reachable.trans left)
        · exact Or.inr (step.reachable.trans right)
  intro v
  obtain ⟨p⟩ := connected.preconnected v.val a
  exact follow p rfl v.property

variable (G : SimpleGraph V) (terminals : Finset V) (R : Supplied G terminals)

/-- The actual replacement is connected, including every retained branch
and all vertices of the ambient replacement walk. -/
theorem replacement_connected (I : Finset ↥R.vertices) (a b : ↥R.vertices)
    (aliveA : a ∉ I) (aliveB : b ∉ I)
    (boundary : ∀ u ∈ I, ∀ v, v ∉ I → R.graph.Adj u v → v = a ∨ v = b)
    (q : G.Walk a.val b.val) :
    (G.induce (((R.vertices \ I.image Subtype.val) ∪ q.support.toFinset : Finset V) : Set V)).Connected := by
  let U := (R.vertices \ I.image Subtype.val) ∪ q.support.toFinset
  have kept (v : ↥R.vertices) (live : v ∉ I) : v.val ∈ U := by
    apply Finset.mem_union_left
    refine Finset.mem_sdiff.mpr ⟨v.property,?_⟩
    rintro member
    obtain ⟨w,hw,same⟩ := Finset.mem_image.mp member
    exact live ((Subtype.ext same : w = v) ▸ hw)
  let projection : R.graph.induce ((I : Set ↥R.vertices)ᶜ) →g G.induce (U : Set V) := {
    toFun := fun v => ⟨v.val.val,kept v.val v.property⟩
    map_rel' := fun edge => R.included edge }
  let walkProjection : G.induce {v | v ∈ q.support} →g G.induce (U : Set V) := {
    toFun := fun v => ⟨v.val,Finset.mem_union_right _ (List.mem_toFinset.mpr v.property)⟩
    map_rel' := fun edge => edge }
  have walkReach (v : V) (hv : v ∈ q.support) (live : v ∈ U) :
      (G.induce (U : Set V)).Reachable ⟨v,live⟩ ⟨a.val,kept a aliveA⟩ := by
    exact (q.connected_induce_support.preconnected
      ⟨v,hv⟩ ⟨a.val,q.start_mem_support⟩).map walkProjection
  have all (v : ↥(U : Set V)) :
      (G.induce (U : Set V)).Reachable v ⟨a.val,kept a aliveA⟩ := by
    rcases Finset.mem_union.mp v.property with retained | onWalk
    · have hs := Finset.mem_sdiff.mp retained
      let x : ↥R.vertices := ⟨v.val,hs.1⟩
      have live : x ∉ I := fun h => hs.2 (Finset.mem_image.mpr ⟨x,h,rfl⟩)
      rcases reaches_end R.graph R.tree.connected I a b aliveA aliveB boundary ⟨x,live⟩ with left | right
      · exact left.map projection
      · exact (right.map projection).trans (walkReach b.val q.end_mem_support (kept b aliveB))
    · exact walkReach v.val (by simpa using onWalk) v.property
  letI : Nonempty (U : Set V) := ⟨⟨a.val,kept a aliveA⟩⟩
  exact ⟨fun v w => (all v).trans (all w).symm⟩

/-- Minimality charges every deleted vertex to a new vertex of the bypass.
The two retained endpoints cannot be charged again. -/
lemma replacement_walk_budget (I : Finset ↥R.vertices) (a b : ↥R.vertices)
    (aliveA : a ∉ I) (aliveB : b ∉ I) (different : a ≠ b)
    (noTerminal : ∀ v ∈ I, v.val ∉ terminals)
    (q : G.Walk a.val b.val)
    (connected : (G.induce (((R.vertices \ I.image Subtype.val) ∪
      q.support.toFinset : Finset V) : Set V)).Connected) : I.card + 1 ≤ q.length := by
  let J := I.image Subtype.val
  let A := R.vertices \ J
  let W := q.support.toFinset
  have subset : J ⊆ R.vertices := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact x.property
  have preserved : terminals ⊆ A ∪ W := by
    intro t ht
    apply Finset.mem_union_left
    refine Finset.mem_sdiff.mpr ⟨R.contains ht,?_⟩
    rintro member
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp member
    exact noTerminal v hv ht
  have bound := R.minimal (A ∪ W) ⟨preserved,connected⟩
  have old := Finset.card_sdiff_add_card_eq_card subset
  have fresh : (A ∪ W).card = A.card + (W \ A).card := by
    rw [Finset.card_union]
    have := Finset.card_sdiff_add_card_inter W A
    rw [Finset.inter_comm W A] at this
    omega
  have imageCount : J.card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
  have endpoints : ({a.val,b.val} : Finset V) ⊆ W := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [W]
  have keptEnds : ({a.val,b.val} : Finset V) ⊆ A := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · refine Finset.mem_sdiff.mpr ⟨a.property,?_⟩
      rintro member
      obtain ⟨x,hx,same⟩ := Finset.mem_image.mp member
      exact aliveA ((Subtype.ext same : x = a) ▸ hx)
    · refine Finset.mem_sdiff.mpr ⟨b.property,?_⟩
      rintro member
      obtain ⟨x,hx,same⟩ := Finset.mem_image.mp member
      exact aliveB ((Subtype.ext same : x = b) ▸ hx)
  have small : (W \ A).card ≤ (W \ {a.val,b.val}).card := by
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,
      fun h => (Finset.mem_sdiff.mp hv).2 (keptEnds h)⟩
  have count := Finset.card_sdiff_add_card_eq_card endpoints
  have distinct : a.val ≠ b.val := fun h => different (Subtype.ext h)
  have two : ({a.val,b.val} : Finset V).card = 2 := by simp [distinct]
  rw [two] at count
  have support := List.toFinset_card_le q.support
  have length := q.length_support
  change A.card + J.card = R.vertices.card at old
  change W.card ≤ q.support.length at support
  omega

theorem replacement_length (I : Finset ↥R.vertices) (a b : ↥R.vertices)
    (aliveA : a ∉ I) (aliveB : b ∉ I) (different : a ≠ b)
    (noTerminal : ∀ v ∈ I, v.val ∉ terminals)
    (boundary : ∀ u ∈ I, ∀ v, v ∉ I → R.graph.Adj u v → v = a ∨ v = b)
    (q : G.Walk a.val b.val) : I.card + 1 ≤ q.length :=
  replacement_walk_budget G terminals R I a b aliveA aliveB different noTerminal q
    (replacement_connected G terminals R I a b aliveA aliveB boundary q)

/-- Every terminal-free unbranched tree path is shortest even among paths
allowed to leave the chosen region. -/
theorem corridor_length {a b : ↥R.vertices} (p : R.graph.Walk a b)
    (path : p.IsPath) (different : a ≠ b)
    (regular : ∀ v ∈ p.support, v ≠ a → v ≠ b → R.graph.degree v = 2)
    (noTerminal : ∀ v ∈ p.support, v ≠ a → v ≠ b → v.val ∉ terminals)
    (q : G.Walk a.val b.val) : p.length ≤ q.length := by
  let I := p.support.toFinset \ {a,b}
  have aliveA : a ∉ I := by simp [I]
  have aliveB : b ∉ I := by simp [I]
  have noTerminal' : ∀ v ∈ I, v.val ∉ terminals := by
    intro v hv
    have member := Finset.mem_sdiff.mp hv
    have ends : v ≠ a ∧ v ≠ b := by simpa using member.2
    exact noTerminal v (List.mem_toFinset.mp member.1) ends.1 ends.2
  have boundary : ∀ u ∈ I, ∀ v, v ∉ I → R.graph.Adj u v → v = a ∨ v = b := by
    intro u hu v live edge
    have member := Finset.mem_sdiff.mp hu
    have ends : u ≠ a ∧ u ≠ b := by simpa using member.2
    have onPath : u ∈ p.support := List.mem_toFinset.mp member.1
    have same := internal_neighbours R.graph p path u onPath ends.1 ends.2
      (regular u onPath ends.1 ends.2) v edge
    by_contra absent
    apply live
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr same,by simpa using absent⟩
  have bound := replacement_length G terminals R I a b aliveA aliveB different
    noTerminal' boundary q
  have subset : ({a,b} : Finset ↥R.vertices) ⊆ p.support.toFinset := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp
  have count := Finset.card_sdiff_add_card_eq_card subset
  have two : ({a,b} : Finset ↥R.vertices).card = 2 := by simp [different]
  rw [two,List.toFinset_card_of_nodup path.support_nodup,p.length_support] at count
  change I.card + 2 = p.length + 1 at count
  omega

theorem corridor_distance {a b : ↥R.vertices} (p : R.graph.Walk a b)
    (path : p.IsPath) (different : a ≠ b)
    (regular : ∀ v ∈ p.support, v ≠ a → v ≠ b → R.graph.degree v = 2)
    (noTerminal : ∀ v ∈ p.support, v ≠ a → v ≠ b → v.val ∉ terminals) :
    p.length = G.dist a.val b.val := by
  let inclusion : R.graph →g G := ⟨Subtype.val,fun edge => R.included edge⟩
  obtain ⟨q,shortest⟩ := (p.map inclusion).reachable.exists_walk_length_eq_dist
  have lower := corridor_length G terminals R p path different regular noTerminal q
  have upper := G.dist_le (p.map inclusion)
  rw [shortest] at lower
  rw [Walk.length_map] at upper
  change G.dist a.val b.val ≤ p.length at upper
  exact le_antisymm lower upper

/-- No external-shortcut hypothesis is assumed: internal vertices outside
the supplied marked set are enough. -/
theorem unmarked_path_isometric (two : 2 ≤ terminals.card)
    {a b : ↥R.vertices} (p : R.graph.Walk a b) (path : p.IsPath)
    (different : a ≠ b)
    (unmarked : ∀ v ∈ p.support, v ≠ a → v ≠ b →
      v ∉ marked R.graph (MinimumRegionGeometry.regionTerminals G terminals R)) :
    p.length = G.dist a.val b.val := by
  apply corridor_distance G terminals R p path different
  · intro v member va vb
    exact MinimumRegionGeometry.regular G terminals R two v (unmarked v member va vb)
  · intro v member va vb terminal
    apply unmarked v member va vb
    apply Finset.mem_union_left
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,terminal⟩

/-- A bypass of a longer tree path can replace its initial unbranched
segment. The retained suffix is not charged as new work. -/
theorem prefix_length {x a y : ↥R.vertices}
    (p : R.graph.Walk x a) (s : R.graph.Walk a y)
    (path : (p.append s).IsPath) (different : x ≠ a) (xy : x ≠ y)
    (regular : ∀ v ∈ p.support, v ≠ x → v ≠ a → R.graph.degree v = 2)
    (noTerminal : ∀ v ∈ p.support, v ≠ x → v ≠ a → v.val ∉ terminals)
    (q : G.Walk x.val y.val) : p.length ≤ q.length := by
  let I := p.support.toFinset \ {x,a}
  let A := R.vertices \ I.image Subtype.val
  let inclusion : R.graph →g G := ⟨Subtype.val,fun edge => R.included edge⟩
  have aliveX : x ∉ I := by simp [I]
  have aliveA : a ∉ I := by simp [I]
  have suffixAlive (v : ↥R.vertices) (hv : v ∈ s.support) : v ∉ I := by
    intro member
    have h := Finset.mem_sdiff.mp member
    have va : v ≠ a := by simpa using fun (e : v = a) => h.2 (by simp [e])
    exact path.ne_of_mem_support_of_append va (List.mem_toFinset.mp h.1) hv rfl
  have aliveY := suffixAlive y s.end_mem_support
  have noTerminal' : ∀ v ∈ I, v.val ∉ terminals := by
    intro v hv
    have member := Finset.mem_sdiff.mp hv
    have ends : v ≠ x ∧ v ≠ a := by simpa using member.2
    exact noTerminal v (List.mem_toFinset.mp member.1) ends.1 ends.2
  have boundary : ∀ u ∈ I, ∀ v, v ∉ I → R.graph.Adj u v → v = x ∨ v = a := by
    intro u hu v live edge
    have member := Finset.mem_sdiff.mp hu
    have ends : u ≠ x ∧ u ≠ a := by simpa using member.2
    have onPath : u ∈ p.support := List.mem_toFinset.mp member.1
    have same := internal_neighbours R.graph p path.of_append_left u onPath ends.1 ends.2
      (regular u onPath ends.1 ends.2) v edge
    by_contra absent
    exact live (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr same,by simpa using absent⟩)
  let bypass := q.append (s.reverse.map inclusion)
  have connected := replacement_connected G terminals R I x a aliveX aliveA boundary bypass
  have suffixKept : ∀ v ∈ (s.reverse.map inclusion).support, v ∈ A := by
    intro v hv
    rw [Walk.support_map,List.mem_map] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    refine Finset.mem_sdiff.mpr ⟨w.property,?_⟩
    intro member
    obtain ⟨u,hu,same⟩ := Finset.mem_image.mp member
    apply suffixAlive w (by simpa only [Walk.support_reverse,List.mem_reverse] using hw)
    exact (Subtype.ext same : u = w) ▸ hu
  have equal : A ∪ bypass.support.toFinset = A ∪ q.support.toFinset := by
    ext v
    simp only [Finset.mem_union,List.mem_toFinset,bypass,Walk.mem_support_append_iff]
    exact ⟨fun h => by rcases h with h | h | h
                       · exact Or.inl h
                       · exact Or.inr h
                       · exact Or.inl (suffixKept v h),
      fun h => by rcases h with h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)⟩
  change (G.induce ((A ∪ bypass.support.toFinset : Finset V) : Set V)).Connected at connected
  rw [equal] at connected
  have bound := replacement_walk_budget G terminals R I x y aliveX aliveY xy noTerminal' q connected
  have subset : ({x,a} : Finset ↥R.vertices) ⊆ p.support.toFinset := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp
  have count := Finset.card_sdiff_add_card_eq_card subset
  have two : ({x,a} : Finset ↥R.vertices).card = 2 := by simp [different]
  rw [two,List.toFinset_card_of_nodup path.of_append_left.support_nodup,p.length_support] at count
  change I.card + 2 = p.length + 1 at count
  omega

end
end FourColor.MinimumCorridorGeometry
