import MettapediaFourColor.LocalCubeTile

/-!
# Four-terminal bounds summed over the six squares

The only enumeration here involves the eight corners. It makes no
restrictions on the other twelve sites.
-/
namespace FourColor.Augment.Local.Dod
open SimpleGraph Mettapedia.GraphTheory.FourColor TwoCellCycleObstruction
noncomputable section

def cube (f : Quad) (a b c d e i g h : F2) :=
  f a d b c + (f b h c g + (f c d i g + (f d i a e + (f e i g h + f e h a b))))

def count8 (a b c d e i g h : F2) :=
  bit a + (bit b + (bit c + (bit d + (bit e + (bit i + (bit g + bit h))))))

def limit (k c t : ℕ) :=
  k = 0 ∨ (k = 1 ∧ c = 3 ∧ t = 0) ∨ (k = 2 ∧ c = 5 ∧ t = 3) ∨ 6 ≤ c ∨ 4 < k

set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 16
theorem eight : ∀ a b c d e i g h : F2,
    limit (count8 a b c d e i g h) (cube cut a b c d e i g h) (cube allowance a b c d e i g h) ∧
    6 ≤ cube price a b c d e i g h ∧
    (cube loss a b c d e i g h < 6 → b = a ∧ c = a ∧ d = a ∧ e = a ∧ i = a ∧ g = a ∧ h = a) := by
  unfold limit
  decide +kernel

theorem read (q : V → F2) (f : Quad) : total (charge q f) =
    cube f (q 0) (q 3) (q 6) (q 8) (q 11) (q 13) (q 15) (q 17) := by
  simp only [total,tiles,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rfl

theorem classify (q : V → F2) :
    limit (pop q) (total (charge q cut)) (total (charge q allowance)) ∧
    6 ≤ total (charge q price) ∧
    (total (charge q loss) < 6 → ∀ i ∈ corners, q i = q 0) := by
  simp only [read]
  have h := eight (q 0) (q 3) (q 6) (q 8) (q 11) (q 13) (q 15) (q 17)
  refine ⟨?_,h.2.1,fun e => ?_⟩
  · simpa only [pop,corners,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
      Nat.add_zero,count8] using h.1
  obtain ⟨a,b,c,d,f,g,k⟩ := h.2.2 e
  simp [corners,a,b,c,d,f,g,k]

theorem min_edges (q : V → F2) : 6 ≤ (edges graph q).card := by
  refine (classify q).2.1.trans ((mono ?_).trans (bill (edges graph q)))
  intro u h
  obtain ⟨a,b,c,d,e,_⟩ := real _ h
  have pair {i j : V} (l : graph.Adj i j) :
      same (q i) (q j) = index (edges graph q) i j := by
    have e : s(i, j) ∈ edges graph q ↔ q i = q j := by
      rw [Local.mem]
      exact ⟨fun h => h.2,fun h => ⟨l,h⟩⟩
    simp [same,index,e]
  simp only [Tile.load,← pair a,← pair b,← pair c,← pair d,← pair e]
  exact (local_cost _ _ _ _ _ _).2.2.2

def weight (q : V → F2) (u : Tile) := bit (q u.x) + bit (q u.y)

theorem no_corner (q : V → F2) (k : pop q = 0) (u : Tile) (e : u ∈ tiles) :
    q u.a = 0 ∧ q u.b = 0 ∧ q u.c = 0 ∧ q u.d = 0 := by
  have h : ∀ i ∈ corners, q i = 0 := by
    simp [pop,corners,bit] at k
    simpa [corners] using k
  have b : ∀ v ∈ tiles, v.a ∈ corners ∧ v.b ∈ corners ∧ v.c ∈ corners ∧ v.d ∈ corners :=
    by decide +kernel
  obtain ⟨r,s,t,v⟩ := b u e
  exact ⟨h _ r,h _ s,h _ t,h _ v⟩

theorem shore (q : V → F2) (E : Finset (Sym2 V))
    (crossing : ∀ i j, graph.Adj i j → q i ≠ q j → s(i, j) ∈ E)
    (k : pop q ≤ 4) (l : E.card ≤ 5) :
    pop q + total (weight q) ≤ 5 ∧ (E.card ≤ 4 → pop q + total (weight q) ≤ 2) := by
  let f := fun u : Tile => u.load (index E)
  have pay : total f ≤ E.card := bill E
  have piece (u : Tile) (h : u ∈ tiles) :
      charge q cut u ≤ f u ∧
      weight q u + charge q cut u ≤ f u + charge q allowance u ∧
      (pop q = 0 → weight q u + weight q u ≤ f u) := by
    obtain ⟨a,b,c,d,e,_⟩ := real _ h
    have pair {i j : V} (w : graph.Adj i j) : split (q i) (q j) ≤ index E i j := by
      by_cases t : q i = q j
      · simp [split,t]
      simp [split,t,index,crossing _ _ w t]
    have p : load split (q u.a) (q u.b) (q u.c) (q u.d) (q u.x) (q u.y) ≤ f u :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (pair a) (pair b)) (pair c)) (pair d)) (pair e)
    obtain ⟨r,s,t,_⟩ := local_cost (q u.a) (q u.b) (q u.c) (q u.d) (q u.x) (q u.y)
    refine ⟨r.trans p,s.trans (Nat.add_le_add_right p _),fun m => ?_⟩
    obtain ⟨a',b',c',d'⟩ := no_corner q m u h
    exact (t a' b' c' d').trans p
  have m : total (charge q cut) ≤ total f := mono fun u h => (piece u h).1
  have t : total (weight q) + total (charge q cut) ≤ total f + total (charge q allowance) := by
    rw [← plus,← plus]
    exact mono fun u h => (piece u h).2.1
  rcases (classify q).1 with z|r|s|a|b
  · have u : total (weight q) + total (weight q) ≤ total f := by
      rw [← plus]
      exact mono fun i h => (piece i h).2.2 z
    omega
  all_goals omega

end
end FourColor.Augment.Local.Dod
