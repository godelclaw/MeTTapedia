import MettapediaFourColor.LocalPortIndex
import MettapediaFourColor.LocalPortWord

/-!
# Reaching a chosen position of a short face

Normalize the first two names by global transpositions. These can be
performed component by component. At a positive rank the alternation
argument supplies a real component with a rank-lowering footprint.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord

theorem swap_route {W : Type} [Finite W] {H : SimpleGraph W} {p : W → Ink}
    (good : Vertex.Proper H p) (x y : Ink) :
    Vertex.Route H p (Equiv.swap x y ∘ p) := by
  by_cases e : x = y
  · subst y
    rw [Equiv.swap_self,Equiv.coe_refl,Function.id_comp]
    exact .refl
  apply Vertex.from_support good (fun _ _ h => (Equiv.swap x y).injective.ne (good h))
    (mt (ink_zero _ _).mp e)
  intro i j _
  exact (show ∀ x y b c : Ink, b+c = x+y ↔
    Equiv.swap x y b + Equiv.swap x y c = x+y by decide +kernel) x y (p i) (p j)

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart}

def word (D : Data G) (d : Fin k → G.Dart) (p : Face D → Ink) : Word k :=
  fun i => p (outer D (d i))

include sphere in
theorem Cycle.pair (g : Geometry G) (c : Cycle D u d) (i : Fin k) :
    (disk D u).Adj (outer D (d i)) (outer D (d (i+1))) := by
  rw [← c.next]
  exact neighbor sphere g (c.mem i)

include sphere in
theorem Cycle.lower (g : Geometry G) (c : Cycle D u d)
    (ok : Vertex.Proper (disk D u) p) {j : Fin k} (choice : Choice (word D d p) j) :
    ∃ q, Vertex.Step (disk D u) p q ∧
      RimWord.score (word D d q) j < RimWord.score (word D d p) j := by
  obtain ⟨a,nz,many,fall⟩ := choice
  obtain ⟨i,r,s,e,f,h,ir,is,rs⟩ := Finset.two_lt_card_iff.mp many
  have turn (i) (t : bit a (word D d p i) ≠ bit a (word D d p (i+1))) :
      crosses D p a (d i) := by
    unfold crosses
    rw [c.next]
    exact t
  obtain ⟨l,hl,y,hy,eq,apart⟩ := split_pair sphere g (c.mem i) (c.mem r) (c.mem s)
    (c.inj.ne ir) (c.inj.ne is) (c.inj.ne rs)
    (turn i (Finset.mem_filter.mp e).2) (turn r (Finset.mem_filter.mp f).2)
    (turn s (Finset.mem_filter.mp h).2)
  obtain ⟨v,rfl⟩ := c.onto l hl
  obtain ⟨w,rfl⟩ := c.onto y hy
  let H := Vertex.chains (disk D u) p a
  let root := outer D (d v)
  let b (i : Fin k) := decide (H.Reachable root (outer D (d i)))
  have pattern : Pattern (word D d p) a b := by
    constructor
    · intro z same
      have edge : H.Adj (outer D (d z)) (outer D (d (z+1))) :=
        ⟨Cycle.pair sphere g c z,(show ∀ a x y : Ink, a ≠ 0 → x ≠ y →
          bit a x = bit a y → x+y = a by decide +kernel) _ _ _ nz
          (ok (Cycle.pair sphere g c z)) same⟩
      have t : H.Reachable root (outer D (d z)) ↔ H.Reachable root (outer D (d (z+1))) :=
        ⟨fun u => u.trans edge.reachable, fun u => u.trans edge.symm.reachable⟩
      simp only [b,t]
    refine ⟨bit a (p root),?_,⟨v,decide_eq_true (.refl root)⟩,⟨w,decide_eq_false apart,eq.symm⟩⟩
    intro z t
    have link : H.Reachable root (outer D (d z)) := of_decide_eq_true t
    rcases Vertex.two_colours link with one|two
    · exact congrArg (bit a) one
    exact (congrArg (bit a) two).trans
      ((show ∀ a r : Ink, bit a (r+a) = bit a r by decide +kernel) _ _)
  refine ⟨Vertex.flip (disk D u) p a root,⟨a,nz,root,rfl⟩,?_⟩
  have eqw : word D d (Vertex.flip (disk D u) p a root) = Child (word D d p) a b := by
    funext z
    simp only [word,Vertex.flip,Child,b,H,decide_eq_true_eq]
    split <;> simp_all only
  rw [eqw]
  exact fall b pattern

include sphere in
theorem Cycle.expose (g : Geometry G) (c : Cycle D u d)
    (ok : Vertex.Proper (disk D u) p) {j : Fin k} (size : k = 5 ∧ j = 0 ∨ k = 6 ∧ j ≠ 0) :
    ∃ q, Vertex.Route (disk D u) p q ∧ Stop (word D d q) j := by
  induction p using WellFounded.induction (measure (fun p => RimWord.score (word D d p) j)).wf with
  | _ p ih =>
    let e := Equiv.swap (word D d p 0) (0 : Ink)
    let r := e ∘ p
    have first : Vertex.Route (disk D u) p r := swap_route ok _ _
    have pr := Vertex.route_proper ok first
    have zero : word D d r 0 = 0 := Equiv.swap_apply_left _ _
    have ne : word D d r 1 ≠ 0 := by
      rw [← zero]
      have h := pr (Cycle.pair sphere g c 0)
      rw [zero_add] at h
      exact h.symm
    let a := Equiv.swap (word D d r 1) ((0,1) : Ink)
    let t := a ∘ r
    have second : Vertex.Route (disk D u) r t := swap_route pr _ _
    have pt := Vertex.route_proper pr second
    have path := first.trans second
    by_cases stop : Stop (word D d t) j
    · exact ⟨t,path,stop⟩
    have norm : word D d t 0 = 0 := by
      change a (word D d r 0) = 0
      rw [zero]
      exact Equiv.swap_apply_of_ne_of_ne ne.symm (by decide)
    have one : word D d t 1 = (0,1) := Equiv.swap_apply_left _ _
    have good : RimWord.Proper (word D d t) := fun i => pt (Cycle.pair sphere g c i)
    obtain ⟨s,h,drop⟩ := Cycle.lower sphere g c pt (RimWord.choose size norm one good stop)
    have cost : RimWord.score (word D d t) j = RimWord.score (word D d p) j :=
      (score_equiv a (word D d r) j).trans (score_equiv e (word D d p) j)
    have route : Vertex.Route (disk D u) p s := .tail path h
    obtain ⟨q,z,w⟩ := ih s (drop.trans_eq cost) (Vertex.route_proper ok route)
    exact ⟨q,route.trans z,w⟩

end
end FourColor.Augment.Local.Port.Dual
