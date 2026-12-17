import MettapediaFourColor.LocalSpatial

/-!
# Sections from graph levels

Levels have bounded size and diameter. Each edge stays on a level
or joins consecutive levels. The vertical edges form a matching.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} {h : V → ℕ}
  {n k i j : ℕ}

def below (h : V → ℕ) (i : ℕ) := Finset.univ.filter fun x => h x < i

def row (h : V → ℕ) (i : ℕ) := Finset.univ.filter fun x => h x = i

def vertical (G : SimpleGraph V) (h : V → ℕ) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ h i ≠ h j
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

structure Levels (G : SimpleGraph V) (h : V → ℕ) (n k : ℕ) : Prop where
  range : ∀ x, h x < n
  hit : ∀ i, i < n → ∃ x, h x = i
  step : ∀ ⦃x y⦄, G.Adj x y → h x ≤ h y + 1
  wire : ∀ x, ∃! y, G.Adj x y ∧ h x ≠ h y
  size : ∀ i, i < n → (row h i).card ≤ k
  close : ∀ x y, h x = h y → G.dist x y ≤ k

theorem mem_below {x : V} : x ∈ below h i ↔ h x < i := by simp [below]

theorem mem_row {x : V} : x ∈ row h i ↔ h x = i := by simp [row]

theorem Levels.levels (t : Levels G h n k) : below h n = Finset.univ := by
  ext x
  simp [below,t.range x]

theorem Levels.below_mono (le : i ≤ j) : below h i ⊆ below h j :=
  fun _ m => mem_below.mpr ((mem_below.mp m).trans_le le)

theorem Levels.successor : below h (i+1) \ below h i = row h i := by
  ext x
  rw [Finset.mem_sdiff,mem_below,mem_below,mem_row]
  omega

theorem Levels.card (t : Levels G h n k) (le : i ≤ j) (b : j ≤ n) :
    j ≤ i + (below h j \ below h i).card := by
  let U := below h j \ below h i
  have a : Finset.range j \ Finset.range i ⊆ U.image h := by
    intro l y
    obtain ⟨u,v⟩ := Finset.mem_sdiff.mp y
    obtain ⟨x,e⟩ := t.hit l ((Finset.mem_range.mp u).trans_le b)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr
      ⟨mem_below.mpr (by rw [e]; exact Finset.mem_range.mp u),
        fun r => v (Finset.mem_range.mpr (e ▸ mem_below.mp r))⟩,e⟩
  have v := (Finset.card_le_card a).trans Finset.card_image_le
  rw [Finset.card_sdiff_of_subset (Finset.range_mono le),Finset.card_range,Finset.card_range] at v
  change j ≤ i + U.card
  omega

theorem Levels.shore (t : Levels G h n k) {x y : V}
    (l : G.Adj x y) (a : x ∈ below h i) (b : y ∉ below h i) : h y = i := by
  have v := t.step l.symm
  rw [mem_below] at a b
  omega

theorem Levels.seam (t : Levels G h n k) (z : i ≤ n) : Seam G k (below h i) := by
  by_cases e : i = n
  · rw [e,t.levels]; exact Seam.full _ _
  choose f hf using fun x => (t.wire x).exists
  refine ⟨(row h i).image fun x => s(f x,x),Finset.card_image_le.trans (t.size i (by omega)),?_⟩
  rintro x y ⟨l,a,b⟩
  have u := t.shore l a b
  have eq := (t.wire y).unique (hf y) (y₂ := x) ⟨l.symm, by
    rw [u]; exact (mem_below.mp a).ne.symm⟩
  exact Finset.mem_image.mpr ⟨y,mem_row.mpr u,by rw [eq]⟩

variable [DecidableRel G.Adj]

theorem Levels.cross (g : Geometry G) (t : Levels G h n k) (b : i + 1 < n) :
    ∃ x y, G.Adj x y ∧ h x = i ∧ h y = i+1 := by
  have find {x y : V} (u : h x ≤ i) (v : h y > i) (l : G.Walk x y) :
      ∃ x y, G.Adj x y ∧ h x = i ∧ h y = i+1 := by
    induction l with
    | nil => omega
    | @cons x z y e _ ih =>
      by_cases a : h z ≤ i
      · exact ih a v
      have := t.step e.symm
      exact ⟨x,z,e,by omega,by omega⟩
  obtain ⟨x,u⟩ := t.hit i (by omega)
  obtain ⟨y,v⟩ := t.hit (i+1) b
  exact find u.le (show h y > i by omega) (g.conn x y).some

theorem Levels.distance (g : Geometry G) (t : Levels G h n k) (x y : V)
    (le : h x ≤ h y) : G.dist x y ≤ k + (h y - h x)*(k+1) := by
  generalize e : h y - h x = m
  induction m generalizing y with
  | zero =>
    rw [Nat.zero_mul,add_zero]
    exact t.close x y (by omega)
  | succ m ih =>
    obtain ⟨a,b,c,u,v⟩ := t.cross g (i := h x + m) (by have := t.range y; omega)
    have z := ih a (by omega) (by omega)
    have d := next_dist g z c
    have r := t.close b y (by omega)
    have w := g.conn.dist_triangle (u := x) (v := b) (w := y)
    rw [Nat.succ_mul]
    omega

def reach (k : ℕ) := k + 40*k*(k+1)

def Levels.sweep (g : Geometry G) (t : Levels G h n k) :
    SpatialSweep G (vertical G h) k k (reach k) := by
  let valid := fun S => ∃ i ≤ n, S = below h i
  have zero : below h 0 = ∅ := by ext; simp [below]
  refine ⟨valid,⟨0,Nat.zero_le _,zero.symm⟩,⟨n,le_rfl,t.levels.symm⟩,?_,?_,?_⟩
  · rintro _ ⟨i,_,rfl⟩ x y e u v
    exact ⟨e,fun l => v (mem_below.mpr (l ▸ mem_below.mp u))⟩
  · rintro _ _ ⟨i,a,rfl⟩ ⟨j,b,rfl⟩ sub size
    by_cases stop : i = n
    · have eq : below h i = Finset.univ := stop ▸ t.levels
      have u : below h j = Finset.univ := Finset.eq_univ_of_forall fun x =>
        sub (eq.symm ▸ Finset.mem_univ _)
      obtain ⟨x⟩ := g.conn.nonempty
      rw [eq,u]
      exact ⟨x,fun _ y _ _ z => (z (Finset.mem_univ y)).elim,
        fun _ y _ _ z => (z (Finset.mem_univ y)).elim,by simp⟩
    obtain ⟨c,hc⟩ := t.hit i (by omega)
    have le : i ≤ j := by
      by_contra! less
      obtain ⟨y,d⟩ := t.hit j (by omega)
      have := mem_below.mp (sub (mem_below.mpr (show h y < i by omega)))
      omega
    have card := t.card le b
    have close (x) (l : i ≤ h x) (r : h x ≤ j) : G.dist c x ≤ reach k :=
      (t.distance g c x (by omega)).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show h x - h c ≤ 40*k by omega)) _)
    refine ⟨c,fun x y e u v => close y (t.shore e u v).ge ((t.shore e u v).le.trans le),
      fun x y e u v => close y (le.trans (t.shore e u v).ge) (t.shore e u v).le,?_⟩
    intro x e
    rw [Finset.mem_sdiff,mem_below,mem_below] at e
    exact close x (by omega) (by omega)
  · suffices ∀ j ≤ n, Relation.ReflTransGen (fun S T : Finset V =>
        S ⊆ T ∧ (T \ S).card ≤ k ∧ Seam G k T ∧ valid T) ∅ (below h j) by
      rw [← t.levels]
      exact this n le_rfl
    intro j b
    induction j with
    | zero => rw [zero]
    | succ i ih =>
      refine .tail (ih (by omega)) ⟨below_mono (Nat.le_succ i),?_,t.seam b,_,b,rfl⟩
      rw [successor]
      exact t.size i b

end
end FourColor.Augment.Local
