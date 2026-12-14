import MettapediaFourColor.FiveSixEighteen

/-!
# Detecting midpoint subdivisions by a single independence test

Mark all fives. From a mark, go through an adjacent six and mark the
opposite neighbour. If no two marks touch, every remaining vertex has
exactly two opposite marks around it. The resulting coarse map is intrinsic.
-/
namespace FourColor.MidpointSubdivision

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open SixContactCycle WheelNeighborhood

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rot : Data G) (sph : SphericalSixStarSupply.Sphere G rot)
  (deg : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

/-- The least set containing the fives and closed under crossing a six. -/
def forced (v : V) : Prop :=
  ∃ x, G.degree x = 5 ∧ Relation.ReflTransGen (oppositeStep rot) x v

def clash : Prop := ∃ x y, G.Adj x y ∧ forced rot x ∧ forced rot y

variable (m : V → Prop) (seeds : ∀ x, G.degree x = 5 → m x)
  (propagate : ∀ x y, m x → oppositeStep rot x y → m y)
  (apart : ∀ ⦃x y⦄, G.Adj x y → m x → ¬ m y)

include sph deg seeds propagate apart in
/-- Each neighbour of a touched midpoint is either a corner or next to one.
This is the entire local argument for propagating coverage. -/
private theorem neighbourhood (d : G.Dart) (start : m d.fst) :
    (∀ i : Fin 6, m (neighbor rot d.symm i) ↔ i = 0 ∨ i = 3) ∧
    ∀ z, G.Adj d.snd z → m z ∨ ∃ w, G.Adj z w ∧ m w := by
  have six : G.degree d.snd = 6 :=
    (deg _).resolve_left fun h => apart d.adj start (seeds _ h)
  obtain ⟨L,eq⟩ := link rot sph deg d.symm (n := 6) six
  have zero : m (L.r 0) := by simpa [eq,neighbor,WheelNeighborhood.around] using start
  have three : m (L.r 3) := by
    rw [eq]
    exact propagate _ _ start ⟨d,rfl,six,rfl⟩
  have sides (i : Fin 6) : i = 0 ∨ i = 3 ∨ Side i 0 ∨ Side i 3 :=
    (by decide : ∀ j : Fin 6, j = 0 ∨ j = 3 ∨ Side j 0 ∨ Side j 3) i
  constructor
  · intro i
    rw [← eq]
    constructor
    · intro hi
      rcases sides i with h|h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact (apart ((L.ring _ _).mpr h) hi zero).elim
      · exact (apart ((L.ring _ _).mpr h) hi three).elim
    · rintro (rfl|rfl)
      · exact zero
      · exact three
  · intro z edge
    obtain ⟨i,rfl⟩ := L.cover z edge
    rcases sides i with rfl|rfl|h|h
    · exact Or.inl zero
    · exact Or.inl three
    · exact Or.inr ⟨_,(L.ring _ _).mpr h,zero⟩
    · exact Or.inr ⟨_,(L.ring _ _).mpr h,three⟩

include sph deg seeds propagate apart in
theorem pattern_of_closed : Pattern rot m := by
  have localStep := neighbourhood rot sph deg m seeds propagate apart
  refine ⟨deg,fun v h => (deg v).resolve_left (fun f => h (seeds v f)),
    fun e => apart e,?_,fun d hd => (localStep d hd).1⟩
  intro v hv
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < (SixStarCounting.defects G).card by
    rw [SphericalSixStarSupply.defects_twelve G rot sph deg]; decide)
  have five := (deg s).resolve_right (Finset.mem_filter.mp hs).2
  have cover {a b : V} (walk : G.Walk a b) (hb : m b) :
      m a ∨ ∃ w, G.Adj a w ∧ m w := by
    induction walk with
    | nil => exact Or.inl hb
    | @cons x y _ e _ ih =>
      rcases ih hb with h | ⟨w,edge,hw⟩
      · exact Or.inr ⟨y,e,h⟩
      · exact (localStep ⟨(w,y),edge.symm⟩ hw).2 x e.symm
  obtain ⟨walk⟩ := sph.connected v s
  exact (cover walk (seeds s five)).resolve_left hv

include sph deg in
theorem pattern_of_no_clash (none : ¬ clash rot) : Pattern rot (forced rot) := by
  apply pattern_of_closed rot sph deg
  · exact fun x h => ⟨x,h,.refl⟩
  · rintro x y ⟨u,h,path⟩ e
    exact ⟨u,h,path.tail e⟩
  · exact fun x y e hx hy => none ⟨x,y,e,hx,hy⟩

include sph deg in
theorem recognition_iff : (∃ m, Pattern rot m) ↔ ¬ clash rot := by
  constructor
  · rintro ⟨m,P⟩ ⟨x,y,e,⟨a,ha,ax⟩,⟨b,hb,by'⟩⟩
    exact P.separate e ((marks_iff rot P sph a x ha).mpr ax)
      ((marks_iff rot P sph b y hb).mpr by')
  · exact fun h => ⟨_,pattern_of_no_clash rot sph deg h⟩

include sph deg in
theorem colourable_through_sixty_six (small : Fintype.card V ≤ 66)
    (none : ¬ clash rot) : G.Colorable 4 := by
  have P := pattern_of_no_clash rot sph deg none
  have count := vertex_count rot P sph
  obtain ⟨root⟩ := dart_exists rot P sph
  obtain ⟨C⟩ := FiveSixEighteen.colourable (coarseRotation rot P sph root)
    (coarseSphere rot P sph root) (coarseDegrees rot P sph root) (by omega)
  exact ⟨lift rot P sph root G (fun _ _ e => Or.inl e) C⟩

/-- Either two fives touch, or a straight crossing from a five through
a six ends at a six next to a different five. Extra contacts are allowed. -/
def shortClash : Prop :=
  (∃ x y, G.degree x = 5 ∧ G.Adj x y ∧ G.degree y = 5) ∨
    ∃ x y z, G.degree x = 5 ∧ oppositeStep rot x y ∧
      G.degree y = 6 ∧ G.Adj y z ∧ G.degree z = 5 ∧ x ≠ z

include sph deg in
private theorem across_nonadjacent {x y : V} (step : oppositeStep rot x y) :
    ¬ G.Adj y x := by
  obtain ⟨d,rfl,six,rfl⟩ := step
  obtain ⟨L,eq⟩ := link rot sph deg d.symm (n := 6) six
  have far : ¬ G.Adj (L.r 3) (L.r 0) :=
    fun e => (by decide : ¬ Side (3 : Fin 6) 0) ((L.ring 3 0).mp e)
  rw [eq] at far
  simpa [neighbor,WheelNeighborhood.around] using far

include sph deg in
/-- Without an all-six star, arbitrarily long paths are unnecessary.
A single crossing beyond a seed suffices to witness any conflict. -/
theorem short_iff (missing : ¬ SixStarCounting.AllSixStar G) :
    shortClash rot ↔ clash rot := by
  constructor
  · rintro (⟨x,y,hx,e,hy⟩|⟨x,y,z,hx,xy,_,e,hz,_⟩)
    · exact ⟨x,y,e,⟨x,hx,.refl⟩,⟨y,hy,.refl⟩⟩
    · exact ⟨y,z,e,⟨x,hx,.single xy⟩,⟨z,hz,.refl⟩⟩
  · intro conflict
    by_contra h
    apply (recognition_iff rot sph deg).mp _ conflict
    refine ⟨fun v => G.degree v = 5,?_⟩
    apply pattern_of_closed rot sph deg
    · exact fun _ f => f
    · intro x y hx xy
      apply (deg y).resolve_right
      intro six
      obtain ⟨z,e,hz⟩ : ∃ z, G.Adj y z ∧ G.degree z ≠ 6 := by
        by_contra! all
        exact missing ⟨y,six,all⟩
      exact h (.inr ⟨x,y,z,hx,xy,six,e,(deg z).resolve_right hz,
        fun eq => across_nonadjacent rot sph deg xy (eq.symm ▸ e)⟩)
    · exact fun x y e hx hy => h (.inl ⟨x,y,hx,e,hy⟩)

include sph deg in
/-- If neither a flat star nor a short conflict exists, the only corners
are the twelve fives. The sphere has 42 vertices and the lift colours it. -/
theorem no_star_alternative (missing : ¬ SixStarCounting.AllSixStar G) :
    shortClash rot ∨ (Fintype.card V = 42 ∧ G.Colorable 4) := by
  by_cases c : clash rot
  · exact Or.inl ((short_iff rot sph deg missing).mpr c)
  have P := pattern_of_no_clash rot sph deg c
  have count : Fintype.card (Vertex (forced rot)) = 12 := by
    rw [← SphericalSixStarSupply.defects_twelve G rot sph deg]
    apply Fintype.card_of_subtype
    intro v
    simp only [SixStarCounting.defects, Finset.mem_filter, Finset.mem_univ,true_and]
    constructor
    · exact fun h => ⟨v,(deg v).resolve_right h,.refl⟩
    · intro hv six
      exact missing ⟨v,six,fun w e => P.midpoint_six w (P.separate e hv)⟩
  have := vertex_count rot P sph
  exact Or.inr ⟨by omega,colourable_of_small rot P sph G (fun _ _ e => Or.inl e) (by omega)⟩

include sph deg in
/-- The induction may focus its remaining source obligation on an actual
short conflict. The two strict induction hypotheses are still required. -/
theorem remaining_or_colourable
    (native : NativeTwoSeamContinuation.Smaller rot.toRotationSystem)
    (sources : NativeSourceReturnFrontier.SourceSmaller rot.toRotationSystem) :
    G.Colorable 4 ∨ (FiveSixSeventeen.Remaining rot ∧
      19 ≤ Fintype.card V ∧ shortClash rot) := by
  rcases FiveSixSeventeen.supplied rot sph deg native sources with solved | rest
  · exact Or.inl solved
  rcases no_star_alternative rot sph deg rest.previous.2.1 with conflict | solved
  · exact Or.inr ⟨rest,FiveSixEighteen.residual_size rot sph deg rest,conflict⟩
  · exact Or.inl solved.2

end
end FourColor.MidpointSubdivision
