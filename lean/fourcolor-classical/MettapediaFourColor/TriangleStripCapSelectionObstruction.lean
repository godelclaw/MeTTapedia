import MettapediaFourColor.TriangleStripTransportObstruction
import MettapediaFourColor.GraphDiskEuler

/-!
# A triangulated exterior prevents repair to two available cap colours

The ordinary branch of end growth depends on the old cap colour. Requiring
a repaired boundary to admit both cap colours would resolve that choice,
but this stronger repair domain is not always reachable. An exterior chord
forces the three neighbours of the cap to use three distinct colours in
every exterior colouring. The cap therefore has a unique colour.

The obstruction retains actual colourings of the same exterior, including
every possible recolouring. Its nine-port example is a planar triangulated
disk and is compatible with a complete colouring of the R007 presentation.
The same colour argument applies to R013. This does not refute repair into
either strip's full extension domain or another end-growth argument.
The exhibited exterior is not a minimal-counterexample example.

The source configurations are due to Robertson, Sanders, Seymour and Thomas;
Gonthier and Werner; and Chris Emery's Lean port. The disk closure theorem
reuses the Gonthier/Emery Kempe theorem, without a Four Colour existence theorem.
-/

namespace FourColor.TriangleStripCapSelectionObstruction

open Color KempeBoundarySplit SimpleGraph
open Mettapedia.GraphTheory.FourColor.SimpleGraphDartRotation

private theorem missing_pair : ∀ a b c x y : Color,
    a ≠ b → b ≠ c → x ≠ a → x ≠ b → x ≠ c →
    y ≠ a → y ≠ b → y ≠ c → x ≠ y → a = c := by
  intro a b c x y hab hbc hxa hxb hxc hya hyb hyc hxy
  by_contra hac
  have injective : Function.Injective (![a,b,c,x,y] : Fin 5 → Color) := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all
  have impossible := Fintype.card_le_of_injective _ injective
  have size : Fintype.card Color = 4 := by decide +kernel
  rw [Fintype.card_fin,size] at impossible
  omega

/-- Two actual cap choices agree at every boundary port. -/
def JointCap {V : Type*} (G : SimpleGraph V) (a b c : V)
    (tail : List V) (cap : V) (et : List Color) : Prop :=
  ∃ k l : G.Coloring Color,
    et = trace ((a::b::c::tail).map k) ∧
    (∀ v ∈ a::b::c::tail, k v = l v) ∧ k cap ≠ l cap

/-- This necessary condition uses one common boundary, not its marginals. -/
theorem joint_cap_first_edges {V : Type*} (G : SimpleGraph V)
    (a b c : V) (tail : List V) (cap : V)
    (ab : G.Adj a b) (bc : G.Adj b c)
    (ca : G.Adj cap a) (cb : G.Adj cap b) (cc : G.Adj cap c)
    {et : List Color} (joint : JointCap G a b c tail cap et) :
    et.getD 0 c0 = et.getD 1 c0 := by
  obtain ⟨k,l,rfl,agree,different⟩ := joint
  have ha := agree a (by simp)
  have hb := agree b (by simp)
  have hc := agree c (by simp)
  have equal : k a = k c :=
    missing_pair _ _ _ _ _ (k.valid ab) (k.valid bc)
      (k.valid ca) (k.valid cb) (k.valid cc)
      (by simpa only [ha] using l.valid ca)
      (by simpa only [hb] using l.valid cb)
      (by simpa only [hc] using l.valid cc) different
  change k a + k b = k b + k c
  rw [equal,add_comm]

/-- A genuine exterior chord excludes the whole joint domain for all its
colourings. No particular component choices or history are fixed. -/
theorem chord_excludes_joint_cap {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (a b c : V) (tail : List V) (cap : V) (u v w : W) (rest : List W)
    (ab : G.Adj a b) (bc : G.Adj b c)
    (ca : G.Adj cap a) (cb : G.Adj cap b) (cc : G.Adj cap c)
    (chord : H.Adj u w) {et : List Color}
    (outer : GraphTrace H (u::v::w::rest) et) : ¬ JointCap G a b c tail cap et := by
  intro joint
  have equal := joint_cap_first_edges G a b c tail cap ab bc ca cb cc joint
  obtain ⟨C,rfl⟩ := outer
  change C u + C v = C v + C w at equal
  apply C.valid chord
  have cancel : ∀ a b c : Color, a+b=b+c → a=c := by decide +kernel
  exact cancel _ _ _ equal

def stars : Fin 9 → List (Fin 9) :=
  ![[1,2,3,4,5,6,7,8],[2,0],[3,0,1],[4,0,2],[5,0,3],
    [6,0,4],[7,0,5],[8,0,6],[0,7]]

private theorem symmetric : ∀ u v, v ∈ stars u → u ∈ stars v := by decide +kernel
private theorem loopless : ∀ v, v ∉ stars v := by decide +kernel

def exterior : SimpleGraph (Fin 9) where
  Adj u v := v ∈ stars u
  symm := ⟨symmetric⟩
  loopless := ⟨loopless⟩

instance : DecidableRel exterior.Adj := by unfold exterior; infer_instance

def rows : GraphRotationRows.Rows exterior :=
  ⟨stars,by decide +kernel,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(0,1),by decide +kernel⟩ : exterior.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _

def boundary : List exterior.Dart :=
  [⟨(0,1),by decide +kernel⟩,⟨(1,2),by decide +kernel⟩,
   ⟨(2,3),by decide +kernel⟩,⟨(3,4),by decide +kernel⟩,
   ⟨(4,5),by decide +kernel⟩,⟨(5,6),by decide +kernel⟩,
   ⟨(6,7),by decide +kernel⟩,⟨(7,8),by decide +kernel⟩,
   ⟨(8,0),by decide +kernel⟩]

def faceStep (p : Fin 9 × Fin 9) := (p.2,rows.next p.2 p.1)

theorem boundary_chain :
    IsCyclicChain (fun a b => b = rotation.toRotationSystem.phi a) boundary := by
  change IsCyclicChain (fun a b : exterior.Dart => b = rotation.toRotationSystem.phi a) boundary
  have same : (fun a b : exterior.Dart => b = rotation.toRotationSystem.phi a) =
      (fun a b : exterior.Dart => b.toProd = faceStep a.toProd) := by
    funext a b
    exact propext (Dart.ext_iff b (rotation.toRotationSystem.phi a))
  rw [same]
  unfold IsCyclicChain
  decide +kernel

theorem triangles : ∀ d : exterior.Dart, d ∉ boundary →
    rotation.toRotationSystem.phi (rotation.toRotationSystem.phi
      (rotation.toRotationSystem.phi d)) = d := by
  have checked : ∀ u, (stars u).all (fun v => decide
      ((u,v) ∉ boundary.map Dart.toProd → faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  intro d outside
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  have absent : d.toProd ∉ boundary.map Dart.toProd := by
    intro h
    obtain ⟨e,he,eq⟩ := List.mem_map.mp h
    exact outside (Dart.ext _ _ eq ▸ he)
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj) absent

theorem connected : exterior.Connected := by
  have reach (v : Fin 9) : exterior.Reachable 0 v := by
    by_cases h : v = 0
    · subst v; exact SimpleGraph.Reachable.refl _
    · exact (show exterior.Adj 0 v from
        (by decide +kernel : ∀ v : Fin 9, v ≠ 0 → exterior.Adj 0 v) v h).reachable
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar := by
  have covered : Function.Surjective (fun d : exterior.Dart => d.fst) := by
    intro v
    by_cases h : v = 0
    · subst v; exact ⟨⟨(0,1),by decide +kernel⟩,rfl⟩
    · exact ⟨⟨(v,0),(by decide +kernel : ∀ v : Fin 9, v ≠ 0 → exterior.Adj v 0) v h⟩,rfl⟩
  apply GraphDiskEuler.planar rotation cyclic connected
    covered boundary (by decide +kernel)
    boundary_chain (by decide +kernel) triangles
  rw [rows.dart_count,Nat.card_fin]
  decide +kernel

theorem exterior_closed : KempeClosed (GraphTrace exterior (List.finRange 9)) := by
  have h := PlanarGraphBoundaryClosure.rotation_closed rotation cyclic planar
    boundary boundary_chain (by decide +kernel) triangles
  have ordered : boundary.map (fun d => d.fst) = List.finRange 9 := by decide +kernel
  rwa [ordered] at h

def parentPort (i : Fin 9) : Fin 14 := ⟨i.val,by omega⟩

def parentValues : Fin 14 → Color :=
  ![c0,c1,c2,c1,c3,c1,c2,c1,c3,c3,c0,c2,c3,c2]
def parentColour : TriangleStripTransportObstruction.parent.Coloring Color :=
  .mk parentValues (by decide +kernel)
def exteriorColour : exterior.Coloring Color :=
  .mk (fun i => parentValues (parentPort i)) (by decide +kernel)

/-- The same complete parent witness agrees with the physical exterior. -/
theorem initially_compatible : ∀ i,
    parentColour (parentPort i) = exteriorColour i := by intro i; rfl

def parentTail : List (Fin 14) := [3,4,5,6,7,8]
def targetTail : List (Fin 16) := [3,4,5,6,7,8,9]

theorem parent_excluded {et : List Color}
    (outer : GraphTrace exterior (List.finRange 9) et) :
    ¬ JointCap TriangleStripTransportObstruction.parent 0 1 2 parentTail 9 et := by
  apply chord_excludes_joint_cap TriangleStripTransportObstruction.parent exterior
    0 1 2 parentTail 9 0 1 2 [3,4,5,6,7,8]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact outer

/-- No repair, including one that changes the exterior colouring, supplies
the stronger two-cap domain in this exact nine-port example. -/
theorem two_cap_repair_impossible :
    ¬ Repairs (JointCap TriangleStripTransportObstruction.parent 0 1 2 parentTail 9) 9 := by
  intro repair
  let et := trace ((List.finRange 9).map exteriorColour)
  obtain ⟨es,joint,outer⟩ := repair et (by decide +kernel) (by decide +kernel)
    (by decide +kernel) _ exterior_closed ⟨exteriorColour,rfl⟩
  exact parent_excluded outer joint

/-- A second strip presentation has the same cap obstruction whenever its
exterior contains the same chord between the first and third ports. -/
theorem target_excluded {W : Type*} (H : SimpleGraph W) (outside : Fin 10 → W)
    (chord : H.Adj (outside 0) (outside 2)) {et : List Color}
    (outer : GraphTrace H (List.ofFn outside) et) :
    ¬ JointCap TriangleStripTransportObstruction.target 0 1 2 targetTail 10 et :=
  chord_excludes_joint_cap TriangleStripTransportObstruction.target H
    0 1 2 targetTail 10 (outside 0) (outside 1) (outside 2)
    [outside 3,outside 4,outside 5,outside 6,outside 7,outside 8,outside 9]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) chord outer

end FourColor.TriangleStripCapSelectionObstruction
