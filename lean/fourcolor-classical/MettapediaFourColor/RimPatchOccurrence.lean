import MettapediaFourColor.ChordedThetaListRepair
import MettapediaFourColor.ThetaWheelOccurrence

/-!
# Actual occurrences of a coupled rim, with an optional junction chord

The optional edge records the specific interior diagonal exchange which
can defeat wheel recognition. The complete induced active graph, connected
contraction fibre, independent retained vertices and all external stars
are geometric data. No colouring choice is part of an occurrence.
-/

namespace FourColor.RimPatchOccurrence

open SimpleGraph

def core (chorded : Bool) (p q : ℕ) : SimpleGraph (ThetaWheelListRepair.Vertex p q) :=
  if chorded then ChordedThetaListRepair.graph p q else ThetaWheelListRepair.graph p q

instance (chorded : Bool) (p q : ℕ) : DecidableRel (core chorded p q).Adj := by
  cases chorded <;> unfold core <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
    infer_instance

structure Data {V : Type*} (G : SimpleGraph V) where
  chorded : Bool
  p : ℕ
  q : ℕ
  petal : core chorded p q ↪g G
  cluster : Set V
  active_inside : ∀ i, petal i ∈ cluster
  cluster_connected : (G.induce cluster).Connected
  rigid_independent : ∀ v ∈ cluster, v ∉ Set.range petal →
    ∀ w ∈ cluster, w ∉ Set.range petal → ¬ G.Adj v w
  upper_free : Fin (p + 1) → V
  lower_free : Fin (q + 1) → V
  upper_free_outside : ∀ i, upper_free i ∉ cluster
  lower_free_outside : ∀ i, lower_free i ∉ cluster
  upper_free_adj : ∀ i, G.Adj (petal (.inr (.inl i))) (upper_free i)
  lower_free_adj : ∀ i, G.Adj (petal (.inr (.inr i))) (lower_free i)
  junction_ports : ∀ b v, G.Adj (petal (.inl b)) v →
    v ∉ Set.range petal → v ∈ cluster
  upper_ports : ∀ i v, G.Adj (petal (.inr (.inl i))) v →
    v ∉ Set.range petal → v ∈ cluster ∨ v = upper_free i
  lower_ports : ∀ i v, G.Adj (petal (.inr (.inr i))) v →
    v ∉ Set.range petal → v ∈ cluster ∨ v = lower_free i

namespace Data

variable {V : Type*} {G : SimpleGraph V} (P : Data G)

abbrev Index := ThetaWheelListRepair.Vertex P.p P.q
def active : Set V := Set.range P.petal
def support : Set V := P.cluster ∪ (Set.range P.upper_free ∪ Set.range P.lower_free)
def root : V := P.petal (.inl false)

abbrev Vertex := SingleClusterQuotient.Vertex P.cluster
noncomputable def quotient : V → P.Vertex := SingleClusterQuotient.quotient P.cluster
noncomputable def source : SimpleGraph P.Vertex := G.map P.quotient

theorem quotient_active (i : P.Index) : P.quotient (P.petal i) = none :=
  SingleClusterQuotient.quotient_inside P.cluster (P.active_inside i)

theorem quotient_inside {v : V} (h : v ∈ P.cluster) : P.quotient v = none :=
  SingleClusterQuotient.quotient_inside P.cluster h

theorem root_inside : P.root ∈ P.cluster := P.active_inside _
theorem cluster_nonempty : P.cluster.Nonempty := ⟨P.root,P.root_inside⟩
theorem quotient_surjective : Function.Surjective P.quotient :=
  SingleClusterQuotient.surjective P.cluster P.cluster_nonempty

theorem cluster_support : P.cluster ⊆ P.support := Set.subset_union_left
theorem upper_support (i) : P.upper_free i ∈ P.support := Or.inr (Or.inl ⟨i,rfl⟩)
theorem lower_support (i) : P.lower_free i ∈ P.support := Or.inr (Or.inr ⟨i,rfl⟩)

theorem neighbour_support (i : P.Index) {v : V} (edge : G.Adj (P.petal i) v) :
    v ∈ P.support := by
  by_cases active : v ∈ P.active
  · obtain ⟨j,rfl⟩ := active
    exact P.cluster_support (P.active_inside j)
  · rcases i with b | (j | j)
    · exact P.cluster_support (P.junction_ports b v edge active)
    · rcases P.upper_ports j v edge active with inside | rfl
      · exact P.cluster_support inside
      · exact P.upper_support j
    · rcases P.lower_ports j v edge active with inside | rfl
      · exact P.cluster_support inside
      · exact P.lower_support j

theorem strict_darts [Finite V] :
    Nat.card {d : G.Dart // QuotientDartGeometry.keep P.quotient d} < Nat.card G.Dart := by
  have junction : (core P.chorded P.p P.q).Adj (.inl false) (.inl true) := by
    cases P.chorded <;> simp only [core,Bool.false_eq_true,ite_false,ite_true]
    · change (false : Bool) ≠ true
      decide +kernel
    · exact Or.inl (by change (false : Bool) ≠ true; decide +kernel)
  let edge : G.Dart := ⟨(P.petal (.inl false),P.petal (.inl true)),
    P.petal.map_rel_iff.mpr junction⟩
  exact QuotientDartGeometry.strict_darts P.quotient edge
    ((P.quotient_active _).trans (P.quotient_active _).symm)

end Data

/-- The original coupled operation embeds unchanged into the enlarged
operation language. Its exact incidences, rather than just its shape, remain. -/
def ofTheta {V : Type*} {G : SimpleGraph V} (P : ThetaWheelOccurrence.Data G) : Data G where
  chorded := false
  p := P.p
  q := P.q
  petal := P.petal
  cluster := P.cluster
  active_inside := P.active_inside
  cluster_connected := P.cluster_connected
  rigid_independent := P.rigid_independent
  upper_free := P.upper_free
  lower_free := P.lower_free
  upper_free_outside := P.upper_free_outside
  lower_free_outside := P.lower_free_outside
  upper_free_adj := P.upper_free_adj
  lower_free_adj := P.lower_free_adj
  junction_ports := P.junction_ports
  upper_ports := P.upper_ports
  lower_ports := P.lower_ports

end FourColor.RimPatchOccurrence
