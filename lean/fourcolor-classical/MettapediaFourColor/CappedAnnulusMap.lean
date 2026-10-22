import MettapediaFourColor.CappedAnnulus

/-!
# Exact quotients induced by local cap maps

A cap map retains every attachment and lifts every target edge and
attachment to an original one. Applying it at either end gives the
literal mapped simple graph for every annular length. The two end maps
commute, so heterogeneous operations have one common joint quotient.
-/

namespace FourColor.CappedAnnulus

open SimpleGraph
set_option backward.isDefEq.respectTransparency false

structure CapMap (A B : CapData) where
  value : Bool → Cap A → Cap B
  surjective : ∀ side, Function.Surjective (value side)
  edge_sound : ∀ side u v, capAdj A u v → value side u = value side v ∨
    capAdj B (value side u) (value side v)
  attach_sound : ∀ side u c, attach A side u c → attach B side (value side u) c
  edge_complete : ∀ side u v, capAdj B u v → ∃ x y : Cap A,
    capAdj A x y ∧ value side x = u ∧ value side y = v
  attach_complete : ∀ side u c, attach B side u c → ∃ x : Cap A,
    attach A side x c ∧ value side x = u

variable {A B C D : CapData}

def leftProject (M : CapMap A B) (right : CapData) (n : ℕ) :
    Vertex A right n → Vertex B right n
  | .inl (.inl v) => .inl (.inl (M.value false v))
  | .inl (.inr v) => .inl (.inr v)
  | .inr row => .inr row

def rightProject (M : CapMap A B) (left : CapData) (n : ℕ) :
    Vertex left A n → Vertex left B n
  | .inl (.inl v) => .inl (.inl v)
  | .inl (.inr v) => .inl (.inr (M.value true v))
  | .inr row => .inr row

theorem left_sound (M : CapMap A B) (right : CapData) (n : ℕ) :
    ∀ u v : Vertex A right n, (graph A right n).Adj u v →
      leftProject M right n u = leftProject M right n v ∨
        (graph B right n).Adj (leftProject M right n u) (leftProject M right n v) := by
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
  · rcases M.edge_sound false u v edge with same | kept
    · exact Or.inl (congrArg (fun x => Sum.inl (Sum.inl x)) same)
    · exact Or.inr kept
  · exact edge.elim
  · exact Or.inr ⟨edge.1,M.attach_sound false u d edge.2⟩
  · exact edge.elim
  · exact Or.inr edge
  · exact Or.inr edge
  · exact Or.inr ⟨edge.1,M.attach_sound false v c edge.2⟩
  · exact Or.inr edge
  · exact Or.inr edge

theorem right_sound (M : CapMap A B) (left : CapData) (n : ℕ) :
    ∀ u v : Vertex left A n, (graph left A n).Adj u v →
      rightProject M left n u = rightProject M left n v ∨
        (graph left B n).Adj (rightProject M left n u) (rightProject M left n v) := by
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
  · exact Or.inr edge
  · exact edge.elim
  · exact Or.inr edge
  · exact edge.elim
  · rcases M.edge_sound true u v edge with same | kept
    · exact Or.inl (congrArg (fun x => Sum.inl (Sum.inr x)) same)
    · exact Or.inr kept
  · exact Or.inr ⟨edge.1,M.attach_sound true u d edge.2⟩
  · exact Or.inr edge
  · exact Or.inr ⟨edge.1,M.attach_sound true v c edge.2⟩
  · exact Or.inr edge

theorem left_complete (M : CapMap A B) (right : CapData) (n : ℕ) :
    ∀ u v : Vertex B right n, (graph B right n).Adj u v →
      ∃ x y : Vertex A right n, (graph A right n).Adj x y ∧
        leftProject M right n x = u ∧ leftProject M right n y = v := by
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
  · obtain ⟨x,y,original,hx,hy⟩ := M.edge_complete false u v edge
    exact ⟨.inl (.inl x),.inl (.inl y),original,congrArg (fun x => Sum.inl (Sum.inl x)) hx,
      congrArg (fun x => Sum.inl (Sum.inl x)) hy⟩
  · exact edge.elim
  · obtain ⟨x,original,hx⟩ := M.attach_complete false u d edge.2
    exact ⟨.inl (.inl x),.inr (j,d),⟨edge.1,original⟩,
      congrArg (fun x => Sum.inl (Sum.inl x)) hx,rfl⟩
  · exact edge.elim
  · exact ⟨.inl (.inr u),.inl (.inr v),edge,rfl,rfl⟩
  · exact ⟨.inl (.inr u),.inr (j,d),edge,rfl,rfl⟩
  · obtain ⟨y,original,hy⟩ := M.attach_complete false v c edge.2
    exact ⟨.inr (i,c),.inl (.inl y),⟨edge.1,original⟩,rfl,
      congrArg (fun x => Sum.inl (Sum.inl x)) hy⟩
  · exact ⟨.inr (i,c),.inl (.inr v),edge,rfl,rfl⟩
  · exact ⟨.inr (i,c),.inr (j,d),edge,rfl,rfl⟩

theorem right_complete (M : CapMap A B) (left : CapData) (n : ℕ) :
    ∀ u v : Vertex left B n, (graph left B n).Adj u v →
      ∃ x y : Vertex left A n, (graph left A n).Adj x y ∧
        rightProject M left n x = u ∧ rightProject M left n y = v := by
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
  · exact ⟨.inl (.inl u),.inl (.inl v),edge,rfl,rfl⟩
  · exact edge.elim
  · exact ⟨.inl (.inl u),.inr (j,d),edge,rfl,rfl⟩
  · exact edge.elim
  · obtain ⟨x,y,original,hx,hy⟩ := M.edge_complete true u v edge
    exact ⟨.inl (.inr x),.inl (.inr y),original,congrArg (fun x => Sum.inl (Sum.inr x)) hx,
      congrArg (fun x => Sum.inl (Sum.inr x)) hy⟩
  · obtain ⟨x,original,hx⟩ := M.attach_complete true u d edge.2
    exact ⟨.inl (.inr x),.inr (j,d),⟨edge.1,original⟩,
      congrArg (fun x => Sum.inl (Sum.inr x)) hx,rfl⟩
  · exact ⟨.inr (i,c),.inl (.inl v),edge,rfl,rfl⟩
  · obtain ⟨y,original,hy⟩ := M.attach_complete true v c edge.2
    exact ⟨.inr (i,c),.inl (.inr y),⟨edge.1,original⟩,rfl,
      congrArg (fun x => Sum.inl (Sum.inr x)) hy⟩
  · exact ⟨.inr (i,c),.inr (j,d),edge,rfl,rfl⟩

private theorem map_eq {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V → W)
    (sound : ∀ u v, G.Adj u v → p u = p v ∨ H.Adj (p u) (p v))
    (complete : ∀ u v, H.Adj u v → ∃ x y, G.Adj x y ∧ p x = u ∧ p y = v) : G.map p = H := by
  ext u v
  constructor
  · rintro ⟨different,x,y,edge,hx,hy⟩
    rcases sound x y edge with same | kept
    · exact (different (hx.symm.trans (same.trans hy))).elim
    · simpa only [hx,hy] using kept
  · intro edge
    obtain ⟨x,y,lifted,hx,hy⟩ := complete u v edge
    exact ⟨edge.ne,x,y,lifted,hx,hy⟩

theorem left_map (M : CapMap A B) (right : CapData) (n : ℕ) :
    (graph A right n).map (leftProject M right n) = graph B right n :=
  map_eq _ _ _ (left_sound M right n) (left_complete M right n)

theorem right_map (M : CapMap A B) (left : CapData) (n : ℕ) :
    (graph left A n).map (rightProject M left n) = graph left B n :=
  map_eq _ _ _ (right_sound M left n) (right_complete M left n)

theorem left_surjective (M : CapMap A B) (right : CapData) (n : ℕ) :
    Function.Surjective (leftProject M right n) := by
  rintro ((v | v) | row)
  · obtain ⟨w,rfl⟩ := M.surjective false v
    exact ⟨.inl (.inl w),rfl⟩
  · exact ⟨.inl (.inr v),rfl⟩
  · exact ⟨.inr row,rfl⟩

theorem right_surjective (M : CapMap A B) (left : CapData) (n : ℕ) :
    Function.Surjective (rightProject M left n) := by
  rintro ((v | v) | row)
  · exact ⟨.inl (.inl v),rfl⟩
  · obtain ⟨w,rfl⟩ := M.surjective true v
    exact ⟨.inl (.inr w),rfl⟩
  · exact ⟨.inr row,rfl⟩

def jointProject (M : CapMap A B) (N : CapMap C D) (n : ℕ) :
    Vertex A C n → Vertex B D n := rightProject N B n ∘ leftProject M C n

theorem projections_commute (M : CapMap A B) (N : CapMap C D) (n : ℕ) (v : Vertex A C n) :
    jointProject M N n v = leftProject M D n (rightProject N A n v) := by
  rcases v with (v | v) | row <;> rfl

theorem joint_map (M : CapMap A B) (N : CapMap C D) (n : ℕ) :
    (graph A C n).map (jointProject M N n) = graph B D n := by
  rw [jointProject,← SimpleGraph.map_map,left_map,right_map]

end FourColor.CappedAnnulus
