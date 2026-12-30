import MettapediaFourColor.EdgeTurnIslandAngles

/-!
# Every exceptional vertex lies in just one exceptional triangle
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation GoertzelV24FaceDualConnectedness
open ExceptionalCoreOrientation

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] [G.LocallyFinite] (B : Data G)
  (sph : SphericalSixStarSupply.Sphere G B)

local notation "R" => (B.toRotationSystem)

def Wedge (G : SimpleGraph V) (U : V → Prop) (a b c : V) :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧ U b ∧ U c

def Once (G : SimpleGraph V) (U : V → Prop) (a : V) :=
  (∃ b c, Wedge G U a b c) ∧
  ∀ b c u v, Wedge G U a b c → Wedge G U a u v →
    (b = u ∧ c = v) ∨ (b = v ∧ c = u)

def NoSeparation :=
  ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
    Corner B a b c ∨ Corner B a c b

/-- Only residue two requires repair. No vertex has residue one. -/
def Triangulated (G : SimpleGraph V) [G.LocallyFinite] :=
  (∀ a, G.degree a % 3 ≠ 1) ∧
  ∀ a, G.degree a % 3 = 2 → Once G (fun u => G.degree u % 3 = 2) a

include sph

omit sph [G.LocallyFinite] in
theorem flag (U : V → Prop) (d : G.Dart) :
    island R U d ↔ U d.fst ∧ U d.snd ∧ U (tip R d) := by
  unfold island
  rw [target R d]
  exact Iff.rfl

theorem corner_count (large : ∀ a, 3 ≤ G.degree a) (facial : NoSeparation B)
    (U : V → Prop) (a : V) (inside : U a) (once : Once G U a) :
    corners R (island R U) a = 1 := by
  have pick : ∃ d : G.Dart, d.fst = a ∧ U d.snd ∧ U (tip R d) := by
    obtain ⟨b,c,ab,bc,ac,hb,hc⟩ := once.1
    rcases facial a b c ab bc ac.symm with h|h
    · obtain ⟨d,rfl,rfl,ee⟩ := dart_of_corner B sph h
      exact ⟨d,rfl,hc,ee.symm ▸ hb⟩
    · obtain ⟨d,rfl,rfl,ee⟩ := dart_of_corner B sph h
      exact ⟨d,rfl,hb,ee.symm ▸ hc⟩
  have read (d : G.Dart) (atA : d.fst = a) (y : U d.snd) (z : U (tip R d)) :
      Wedge G U a (tip R d) d.snd ∧ Corner B a (tip R d) d.snd := by
    obtain ⟨eq,step⟩ := corner_angle B sph d
    rw [atA] at eq
    exact ⟨⟨eq.choose,step.symm,atA ▸ d.adj,z,y⟩,eq⟩
  obtain ⟨d,hd,hs,ht⟩ := pick
  obtain ⟨wd,cd⟩ := read d hd hs ht
  apply card_eq_one.mpr
  refine ⟨d,?_⟩
  ext e
  rw [mem_filter,mem_singleton]
  constructor
  · intro h
    change G.Dart at e
    have first : e.fst = a := (mem_filter.mp h.1).2
    have pos := (flag B U e).mp h.2
    obtain ⟨we,ce⟩ := read e first pos.2.1 pos.2.2
    rcases once.2 _ _ _ _ we wd with k|⟨k,l⟩
    · exact SimpleGraph.Dart.ext e d (Prod.ext (first.trans hd.symm) k.2)
    rw [k,l] at ce
    exact False.elim (corner_only B sph large cd ce)
  intro e'
  subst e
  exact ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,(flag B U d).mpr ⟨hd.symm ▸ inside,hs,ht⟩⟩

theorem island_supply (large : ∀ a, 3 ≤ G.degree a)
    (facial : NoSeparation B) (h : Triangulated G) :
    Islands R (fun v => G.degree v % 3 = 2) := by
  constructor
  · intro v hv
    exact ⟨(congrArg (· % 3) (EulerianSimpleColouring.degree G B v)).trans hv,
      corner_count B sph large facial _ v hv (h.2 _ hv)⟩
  intro v hv
  rw [EulerianSimpleColouring.degree]
  have := h.1 v
  omega

theorem island_colourable (large : ∀ a, 3 ≤ G.degree a)
    (facial : NoSeparation B) (h : Triangulated G) : G.Colorable 4 :=
  (criterion B sph).mp ⟨_,(passes R (ofSimple B sph) _).mp
    (islands_local R (ofSimple B sph) (island_supply B sph large facial h))⟩


end
end FourColor.EdgeTurn
