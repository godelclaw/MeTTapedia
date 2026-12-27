import MettapediaFourColor.LocalPortResidueSlide

/-!
# Failure at a pentagonal contact

All four choices of the central name are physical independent sets.
Unless some choice gives a gain, at least three of them displace
just one representative each. On each one, after any schedule,
a forced zero or a live blocking set of size at least nine remains.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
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
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}


open Junction.Opposite SphericalTurns



include sphere g in
theorem every_name (state : Narrow G r W) (fail : ¬ ∃ q, Better G r q)
    (h : atMark D p m) (b : Ink) : 0 < freq D p (left D m) b := by
  let u := left D m
  by_contra no
  have far (x : Face D) (e : (dualGraph D).Adj u x) : p x ≠ b := by
    obtain ⟨_,d,_,l,rfl⟩ := e
    intro eq
    exact no (Finset.card_pos.mpr ⟨d,Finset.mem_filter.mpr ⟨(Dual.on_rim _).mpr l,eq⟩⟩)
  let q := Dual.centre u p b
  have good : Vertex.Proper (dualGraph D) q := by
    intro x y e
    by_cases i : x = u
    · subst x
      simp only [q,Dual.centre,ite_eq_right e.ne.symm]
      exact (far _ e).symm
    by_cases j : y = u
    · subst y
      simp only [q,Dual.centre,ite_eq_right e.ne]
      exact far _ e.symm
    simp only [q,Dual.centre,ite_eq_right i,ite_eq_right j]
    intro eq
    exact (touches h e eq).elim i j
  obtain ⟨_,s,_⟩ := Islands.Sides.sound sphere g ⟨q,good⟩
  exact fail (sound_gain g state s)

include sphere g in
theorem three_slides (state : Narrow G r W) (fail : ¬ ∃ q, Better G r q)
    (h : atMark D p m) (size : small D (left D m)) :
    ∃ b, freq D p (left D m) b = 2 ∧ ∀ i, i ≠ b →
      ∃ v, (dualGraph D).Adj (left D m) v ∧ p v = i ∧ ∀ x,
        reserveAt D p (left D m) i x ↔ x = left D m ∨ (p x = i ∧ x ≠ v) := by
  obtain ⟨b,t,once⟩ := singletons size (every_name sphere g state fail h)
  exact ⟨b,t,fun i ne => one_shift sphere (once i ne)⟩

variable {T : Finset (sphereDual sphere).D}
  {U : Submodule K ((sphereDual sphere).D → K)}

include sphere g in
theorem gain_eight (state : Narrow G r W) (a : Apart (sphereDual sphere) A)
    (t : Tighten (demands (sphereDual sphere) A) (space (sphereDual sphere) A) U)
    (s : Stable U (demands (sphereDual sphere) A))
    (steps : Schedule U (demands (sphereDual sphere) A) T)
    (few : Width U T 8) (l : Live U T) : ∃ q, Better G r q := by
  obtain ⟨_,w,_⟩ := field sphere g a ((eight_after t s steps few).mpr l)
  exact sound_gain g state w

include sphere in
theorem reserve_eight (h : atMark D p m) (b : Ink)
    (eq : A = reserveAt D p (left D m) b)
    (t : Tighten (demands (sphereDual sphere) A) (space (sphereDual sphere) A) U)
    (s : Stable U (demands (sphereDual sphere) A))
    (steps : Schedule U (demands (sphereDual sphere) A) T)
    (few : Width U T 8) : fixedAway D p (left D m) b ↔ Live U T := by
  subst A
  exact (four_choices sphere h b).trans (eight_after t s steps few)

include sphere g in
theorem core_or_zero (state : Narrow G r W) (fail : ¬ ∃ q, Better G r q)
    (a : Apart (sphereDual sphere) A)
    (t : Tighten (demands (sphereDual sphere) A) (space (sphereDual sphere) A) U)
    (s : Stable U (demands (sphereDual sphere) A))
    (steps : Schedule U (demands (sphereDual sphere) A) T) :
    (∃ i ∈ T, ∀ x ∈ U, x i = 0) ∨
    (∃ S ⊆ T, 9 ≤ S.card ∧ Block U S ∧ Cap U S ∧ ¬ PairMove U S) := by
  by_cases l : Live U T
  · right
    apply nine_needed t s steps _ l
    intro ok
    obtain ⟨_,w,_⟩ := field sphere g a ok
    exact fail (sound_gain g state w)
  left
  unfold Live at l
  push Not at l
  exact l

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
