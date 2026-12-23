import MettapediaFourColor.LocalPortTourProjection

/-!
# An interval exchange on one side of a colour split

Choose a turn before the return gap is known. After the return,
choose either of the two colour pairs on the interval. Require the
old and new words to offer some common opening. The lifting theorem
retains a complete exterior and a legal opening at every move.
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

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}

namespace Cycle

def half (w : Word k) (a : Ink) (i j : Fin k) (t : F2) : Word k :=
  fun l => if between i j l ∧ bit a (w l) = t then w l + a else w l

abbrev offer (w v : Word k) := ∃ i, freeAt w i ∧ freeAt v i

abbrev ask (w : Word k) (a : Ink) (i : Fin k) (P : Word k → Prop) :=
  a ≠ 0 ∧ Turn w a i ∧ ∀ j, Turn w a j → bit a (w i) ≠ bit a (w j) →
    ∃ t, offer w (half w a i j t) ∧ P (half w a i j t)

open PlanarCuts

include sphere in
theorem Here.half_keep (g : Geometry G) (c : Cycle D u d) (r : Here D u m f p)
    (nz : a ≠ 0) (sep : Separates (disk D u) p a (outer D ∘ d) i j) {t : F2}
    (can : offer (word D d p) (half (word D d p) a i j t)) :
    ∃ q, Here D u m f q ∧ word D d q = half (word D d p) a i j t ∧
      Separates (disk D u) q a (outer D ∘ d) i j := by
  obtain ⟨b,hb,read⟩ := sep
  let l (x : Face D) := if bit a (p x) = t then b x else 0
  have flat : Flat (disk D u) p a l := by
    intro x y e s
    simp only [l,s,hb e s]
  let q := paint p a l
  have eq : word D d q = half (word D d p) a i j t := by
    funext x
    have e : b (outer D (d x)) ≠ 0 ↔ between i j x := read x
    simp only [q,word,paint,l,half,← e]
    by_cases v : bit a (p (outer D (d x))) = t
    · simp [v,ite_not]
    simp [v]
  have same {x y} (e : (disk D u).Adj x y) : p x + p y = a ↔ q x + q y = a := by
    have check (b c : Ink) (ne : b ≠ c) : b+c = a ↔ bit a b = bit a c :=
      (show ∀ a b c : Ink, a ≠ 0 → b ≠ c → (b+c = a ↔ bit a b = bit a c)
        by decide +kernel) a b c nz ne
    have ok := Vertex.route_proper r.proper (sweep.route nz (flat.run r.proper nz))
    rw [check _ _ (r.proper e),check _ _ (ok e),paint_bit,paint_bit]
  have change : OneLayer (word D d p) (word D d q) a t := by
    rw [eq]
    intro x
    unfold half
    split
    next ht => exact .inr ⟨ht.2,rfl⟩
    exact .inl rfl
  rw [← eq] at can
  refine ⟨q,Here.following sphere g c r (.single ⟨Vertex.route_proper r.proper
    (sweep.route nz (flat.run r.proper nz)),a,nz,fun _ _ h => same h,⟨t,change⟩,can⟩),eq,b,?_,read⟩
  intro x y e v
  apply hb e
  simpa only [q,paint_bit] using v

include sphere in
theorem Here.half_step (g : Geometry G) (c : Cycle D u d) (r : Here D u m f p)
    (nz : a ≠ 0) (sep : Separates (disk D u) p a (outer D ∘ d) i j) {t : F2}
    (can : offer (word D d p) (half (word D d p) a i j t)) :
    ∃ q, Here D u m f q ∧ word D d q = half (word D d p) a i j t := by
  obtain ⟨q,h,eq,_⟩ := Here.half_keep sphere g c r nz sep can
  exact ⟨q,h,eq⟩

include sphere in
theorem Here.ask (g : Geometry G) (c : Cycle D u d) (r : Here D u m f p)
    {P : Word k → Prop} (yes : Cycle.ask (word D d p) a i P) :
    ∃ q, Here D u m f q ∧ P (word D d q) := by
  obtain ⟨nz,turn,cases⟩ := yes
  have disk := Cycle.planar sphere c g
  obtain ⟨j,h,_⟩ := disk.paired (p := p) (a := a) (i := i) turn
  obtain ⟨t,pick,dest⟩ := cases j (disk.turns h.symm) (disk.direction h)
  obtain ⟨q,v,eq⟩ := Here.half_step sphere g c r nz h.2 pick
  exact ⟨q,v,eq.symm ▸ dest⟩

end Cycle

end
end FourColor.Augment.Local.Port.Dual
