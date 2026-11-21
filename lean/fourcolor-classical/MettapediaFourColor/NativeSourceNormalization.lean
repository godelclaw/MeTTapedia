import MettapediaFourColor.NativeSimpleNormalization

/-!
# Native cleanup keeps an exact source graph image

Two-star deletion is a genuine graph quotient: the deleted hub maps to
its first neighbour, and every retained vertex is fixed. The same fact
holds for the complete cleanup chain, together with the existing actual
dart projections, complete colour reconstruction and off-core simplicity.
-/
namespace FourColor.NativeSourceNormalization
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianTwoStar
open EulerianDartGeometry NativeSimpleCore

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E)

section Two
variable (d : R.D) (geometry : Geometry R) (two : degree R (R.vertOf d) = 2)
  (nonbase : 3 < Fintype.card V)
local notation "S" => EulerianTwoStar.reduced R d geometry two nonbase
local notation "q" => projectVertex R d geometry two nonbase

theorem two_retained (v : EulerianDartDeletion.Vertex R (keep R d)) : q v.val = v := by
  apply Subtype.ext
  exact project_value R d geometry two nonbase v.val
    ((retained_vertex_iff R d geometry two nonbase v.val).mp v.property)

theorem two_edge {u v : V} (edge : (rotationPrimalGraph R).Adj u v)
    (different : q u ≠ q v) : (rotationPrimalGraph S).Adj (q u) (q v) := by
  have at_hub (w : V) (adjacent : (rotationPrimalGraph R).Adj (R.vertOf d) w)
      (notSame : q (R.vertOf d) ≠ q w) :
      (rotationPrimalGraph S).Adj (q (R.vertOf d)) (q w) := by
    have away : w ≠ R.vertOf d := adjacent.ne.symm
    obtain ⟨x,source,target⟩ := adjacent
    have member : x ∈ R.dartsAt (R.vertOf d) := by simp [RotationSystem.dartsAt,source]
    rw [two_star R geometry d two] at member
    rcases Finset.mem_insert.mp member with first | second
    · subst x
      apply False.elim
      apply notSame
      apply Subtype.ext
      rw [project_hub,project_value R d geometry two nonbase w away]
      exact target
    · have same := Finset.mem_singleton.mp second
      subst x
      apply (induced_adjacency R d geometry two nonbase _ _).mpr
      rw [project_hub,project_value R d geometry two nonbase w away]
      exact ⟨R.rho (R.alpha d),R.vert_rho _,
        (outer_edge_target R d geometry two).trans target⟩
  by_cases first : u = R.vertOf d
  · subst u
    exact at_hub v edge different
  · by_cases second : v = R.vertOf d
    · subst v
      exact (at_hub u edge.symm different.symm).symm
    · apply (induced_adjacency R d geometry two nonbase _ _).mpr
      rw [project_value R d geometry two nonbase u first,
        project_value R d geometry two nonbase v second]
      exact edge

theorem two_graph : (rotationPrimalGraph R).map q = rotationPrimalGraph S := by
  ext u v
  constructor
  · rintro ⟨different,x,y,edge,atX,atY⟩
    have mapped := two_edge R d geometry two nonbase edge (by rwa [atX,atY])
    rwa [atX,atY] at mapped
  · intro edge
    have mapped := SimpleGraph.map_adj_apply' (f := q)
      ((induced_adjacency R d geometry two nonbase u v).mp edge)
      (by simpa only [two_retained] using edge.ne)
    simpa only [two_retained] using mapped
end Two

structure Form extends toNative : NativeTwoNormalization.Form R where
  quotient : V → toNative.Vertex
  retained : ∀ v, quotient (toNative.vertexMap v) = v
  graph_image : (rotationPrimalGraph R).map quotient = rotationPrimalGraph toNative.map


def identity (core : V) (geometry : Geometry R)
    (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4) : Form R where
  toNative := NativeTwoNormalization.identity R core geometry minimum upper remote odd low
  quotient := id
  retained := fun _ => rfl
  graph_image := by
    change (rotationPrimalGraph R).map id = rotationPrimalGraph R
    simp

def prepend (d : R.D) (geometry : Geometry R) (two : degree R (R.vertOf d) = 2)
    (nonbase : 3 < Fintype.card V)
    (next : Form (EulerianTwoStar.reduced R d geometry two nonbase)) : Form R where
  toNative := NativeTwoNormalization.prepend R d geometry two nonbase next.toNative
  quotient := next.quotient ∘ projectVertex R d geometry two nonbase
  retained := by
    intro v
    change next.quotient (projectVertex R d geometry two nonbase (next.vertexMap v).val) = v
    rw [two_retained,next.retained]
  graph_image := by
    change (rotationPrimalGraph R).map
      (next.quotient ∘ projectVertex R d geometry two nonbase) = rotationPrimalGraph next.map
    rw [← SimpleGraph.map_map,two_graph R d geometry two nonbase,next.graph_image]

theorem normalize (core : V) (geometry : Geometry R)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (simple : Away R core) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ F : Form R, Away F.map F.core ∧ F.quotient core = F.core := by
  generalize size : Fintype.card R.D = n
  induction n using Nat.strong_induction_on generalizing V E with
  | h n ih =>
    by_cases small : Fintype.card V ≤ 4
    · exact Or.inl (SimpleGraph.Colorable.mono small
        (rotationPrimalGraph R).colorable_of_fintype)
    · by_cases minimum : ∀ v, 3 ≤ degree R v
      · exact Or.inr ⟨identity R core geometry minimum upper remote odd low,simple,rfl⟩
      · obtain ⟨d,two,marker,upper',remote',odd'⟩ :=
          NativeSimpleNormalization.selected R core geometry upper remote odd minimum
        have nonbase : 3 < Fintype.card V := by omega
        let S := EulerianTwoStar.reduced R d geometry two nonbase
        let C := projectVertex R d geometry two nonbase (R.vertOf (R.alpha d))
        have sphere := sphere_reduced R d geometry two nonbase
        have higher := NativeCoreTwoUpper.upper R d geometry two nonbase upper'
        have lower := NativeCoreTwoStar.remote_minimum R d geometry two nonbase remote'
        have budget := (NativeCoreParity.two_budget R d geometry two nonbase).trans odd'
        have nextLow := NativeCoreTwoUpper.supplied_low R d geometry two nonbase upper'
        have nextSimple : Away S C := by
          rcases marker with hub | adjacent
          · have original : Away R (R.vertOf d) := by simpa only [hub] using simple
            exact away_of_simple S C (NativeSimpleMoves.two_core R geometry d two nonbase original)
          · have away : core ≠ R.vertOf d := by
              rw [← adjacent]
              exact (R.no_self_loops d).symm
            have kept := NativeSimpleMoves.two R core geometry d two nonbase away simple
            change Away S (projectVertex R d geometry two nonbase (R.vertOf (R.alpha d)))
            rw [adjacent]
            exact kept
        have strict : Fintype.card S.D < n := by
          have count := EulerianTwoStar.dart_count_reduced R d geometry two nonbase
          change Fintype.card S.D + 6 = Fintype.card R.D at count
          omega
        rcases ih (Fintype.card S.D) strict S C sphere higher lower budget nextLow nextSimple rfl
          with solved | normalized
        · obtain ⟨full,_⟩ := NativeCoreTwoStar.reconstruct R d geometry two nonbase solved.some
          exact Or.inl ⟨full⟩
        · obtain ⟨F,faithful,coreImage⟩ := normalized
          refine Or.inr ⟨prepend R d geometry two nonbase F,faithful,?_⟩
          have first : projectVertex R d geometry two nonbase core = C := by
            rcases marker with hub | adjacent
            · apply Subtype.ext
              rw [← hub,project_hub]
              exact (project_value R d geometry two nonbase (R.vertOf (R.alpha d))
                (R.no_self_loops d).symm).symm
            · rw [← adjacent]
          change F.quotient (projectVertex R d geometry two nonbase core) = F.core
          rw [first,coreImage]

end
end FourColor.NativeSourceNormalization
