import MettapediaFourColor.LayerDistance

/-! # Supply by pairing defects within distance layers -/
namespace FourColor.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (r : Data G) (s : SphericalSixStarSupply.Sphere G r) {h : V → ℕ}

def NoFlat (G : SimpleGraph V) (h : V → ℕ) :=
  ∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → G.Adj w u → h u = h v → h v ≠ h w

omit [DecidableEq V] in
/-- Pairings need not preserve any edges outside their own horizontal paths. -/
theorem paired (l : Levels G h) (t : NoFlat G h)
    (m : V → V) (inv : Function.Involutive m)
    (same : ∀ u, (horizontal G (bit h)).Reachable u (m u))
    (pres : ∀ u, Odd (G.degree u) → Odd (G.degree (m u)))
    (moves : ∀ u, Odd (G.degree u) → m u ≠ u) : Admissible G h := by
  refine ⟨l,?_,?_⟩
  · rintro u v w a b c ⟨e,f⟩
    exact t a b c ((l.within a).mp e) ((l.within b).mp f)
  intro k
  classical
  let S := Finset.univ.filter fun u => part G (bit h) u = k ∧ Odd (G.degree u)
  have parity : (∑ _u ∈ S, (1:F2)) = 0 := by
    apply Finset.sum_involution (g := fun a _ => m a)
    · intro u _
      exact zmod2_add_self _
    · intro u hu _
      exact moves u (Finset.mem_filter.mp hu).2.2
    · intro u hu
      obtain ⟨_,eq,odd⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (ConnectedComponent.sound (same u)).symm.trans eq,pres u odd⟩
    · exact fun u _ => inv u
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at parity
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp parity)

include s in
/-- A symmetry of order two suffices on connected shells. Fixed vertices
may occur, provided their degrees are even. -/
theorem symmetric (l : Levels G h) (t : NoFlat G h)
    (conn : ∀ u v, h u = h v → (horizontal G (bit h)).Reachable u v)
    (a : G ≃g G) (inv : Function.Involutive a)
    (keep : ∀ u, h (a u) = h u) (moves : ∀ u, Odd (G.degree u) → a u ≠ u) :
    ∃ q, Alternates G (bit h) q := by
  refine ((test r s).mp ?_).2
  exact paired l t a inv (fun u => conn u _ (keep u).symm)
    (fun u hu => by rwa [a.degree_eq]) moves

/-- Read a profile indexed by the vertex labels of a rotation. A row is
the cyclic neighbour list. A route ends at the mate of its start. -/
structure Profile where
  n : ℕ
  row : ℕ → List ℕ
  level : ℕ → ℕ
  mate : ℕ → ℕ
  route : ℕ → List ℕ

namespace Profile
variable (b : Profile)

def path (v : ℕ) : ℕ → List ℕ → Bool
  | i,[] => i == v
  | i,j::rest => j < b.n && (b.row i).contains j && b.level i == b.level j && path v j rest

def localTest (i : ℕ) : Bool :=
  let r := b.row i
  let h := b.level i
  let j := b.mate i
  (h == 0 || r.any (fun k => h == b.level k + 1)) &&
  r.all (fun k => k < b.n && h ≤ b.level k + 1 &&
    (h != b.level k || r.all (fun w => h != b.level w || !(b.row k).contains w))) &&
  (j < b.n && b.mate j == i && b.path j i (b.route i)) &&
  (r.length % 2 == 0 || (j != i && (b.row j).length % 2 == 1))

def check := (List.range b.n).all b.localTest

structure Reads (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin b.n) : Prop where
  edge : ∀ v w, G.Adj v w ↔ (e w).val ∈ b.row (e v).val
  degree : ∀ v, G.degree v = (b.row (e v).val).length

variable {b} {e : V ≃ Fin b.n} (read : Reads b G e)

def height (e : V ≃ Fin b.n) (v : V) := b.level (e v).val

omit [DecidableEq V] in
include read in
theorem follow (u v : V) (walk : List ℕ)
    (w : b.path (e v).val (e u).val walk) :
    (horizontal G (bit (height e))).Reachable u v := by
  induction walk generalizing u with
  | nil =>
    simp only [path,beq_iff_eq] at w
    rw [e.injective (Fin.ext w)]
  | cons j rest ih =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,beq_iff_eq] at w
    obtain ⟨⟨⟨hj,edge⟩,level⟩,tail⟩ := w
    let x := e.symm ⟨j,hj⟩
    have ex : (e x).val = j := by simp [x]
    have a : (horizontal G (bit (height e))).Adj u x :=
      ⟨(read.edge _ _).mpr (by rwa [ex]),by simp only [bit,height,ex,level]⟩
    exact a.reachable.trans (ih x (by rwa [ex]))

omit [DecidableEq V] in
include read in
theorem sound (ok : b.check) : Admissible G (height e) := by
  have good (v : V) := List.all_eq_true.mp ok (e v).val (List.mem_range.mpr (e v).isLt)
  simp only [localTest,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    List.any_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    List.contains_eq_mem,decide_eq_false_iff_not] at good
  let m := fun u => e.symm (⟨_,(good u).1.2.1.1⟩ : Fin b.n)
  have index (u : V) : (e (m u)).val = b.mate (e u).val := by simp [m]
  apply paired (m := m)
  · constructor
    · exact fun u v a => ((good u).1.1.2 _ ((read.edge _ _).mp a)).1.2
    intro u hn
    obtain ⟨i,hi,lt⟩ := (good u).1.1.1.resolve_left hn
    have bound := ((good u).1.1.2 _ hi).1.1
    refine ⟨e.symm ⟨i,bound⟩,(read.edge _ _).mpr (by simpa using hi),?_⟩
    simpa [height] using lt
  · intro u v w a c d uv vw
    have test := ((good u).1.1.2 _ ((read.edge _ _).mp a)).2
    exact ((test.resolve_left (not_not.mpr uv)) _ ((read.edge _ _).mp d.symm)).resolve_left
      (not_not.mpr (uv.trans vw)) ((read.edge _ _).mp c)
  · intro u
    apply e.injective
    apply Fin.ext
    rw [index,index]
    exact (good u).1.2.1.2
  · intro u
    exact follow read _ _ (b.route _) (by rw [index]; exact (good u).1.2.2)
  · intro u h
    rw [read.degree,Nat.odd_iff] at h
    rw [read.degree,index,Nat.odd_iff]
    exact ((good u).2.resolve_left (by omega)).2
  · intro u h eq
    rw [read.degree,Nat.odd_iff] at h
    exact ((good u).2.resolve_left (by omega)).1
      ((index u).symm.trans (congrArg (fun x => (e x).val) eq))

include s read in
theorem reconstruct (ok : b.check) : Nonempty (G.Coloring Color) := by
  obtain ⟨_,q,a⟩ := (test r s).mp (sound read ok)
  exact ⟨colouring G _ q a (fun _ => 0)⟩

end Profile
end
end FourColor.Layer
