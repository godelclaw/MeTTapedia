import Mettapedia.GraphTheory.FourColor.L0BlueCountRows
import Mettapedia.GraphTheory.FourColor.Compositional.FiniteObservationCount
import Mettapedia.GraphTheory.FourColor.PortTangleKempeLocalCount
import Mettapedia.GraphTheory.FourColor.PortTangleKempePaletteCount

/-! # Blue-window counts retain one complete physical class

The local-profile counts and matching-refined counts below count the
same actual complete colourings. Partitioning by an exterior observation
does not replace them with separately realizable marginal witnesses.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BluePhysicalCounts

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
open PortTangleKempeSewnCount L0BlueWindow
open Compositional.FiniteCountCancellation

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
universe u
variable {W K : Type} [Fintype W] [Fintype K] [DecidableEq W] [DecidableEq K]
  (R : PortTangle W K Contact) (cubicR : IsCubic R)
  (first : Coloring (series patch R))

structure Total (p : Fin 16) where
  field : Coloring (series patch R)
  proper : IsProper field
  local_eq : restrict₁ patch R field = profile p
  boundary_eq : word (restrict₂ patch R field) = outsideWord p
  history : History (series patch R) first field

theorem Total.ext {p : Fin 16} {a b : Total R first p} (same : a.field = b.field) : a=b := by
  cases a;cases b;cases same;rfl

instance (p : Fin 16) : Finite (Total R first p) :=
  Finite.of_injective Total.field (fun _ _ h => Total.ext R first h)

def contactMate (m : Fin 9 → Fin 9) : Contact → Contact :=
  fun p => contactOrder.symm (m (contactOrder p))

def actualMate (p : Fin 16) (j : Fin 3) (c : Total R first p) : Fin 9 → Fin 9 :=
  fun q => contactOrder (physicalMate R cubicR (restrict₂ patch R c.field)
    (isProper_restrict₂ patch R c.proper) (pair j) (contactOrder.symm q))

def cellCount (observer : TaitColorPair) (localField : Coloring patch) (boundary : Contact → Color)
    (mate : Contact → Contact) : Nat :=
  Nat.card {c : Cell patch R cubicR observer localField boundary mate //
    History (series patch R) first c.field}

def totalCount (p : Fin 16) : Nat := Nat.card (Total R first p)

def counts (v : Nat) : Nat :=
  if varEntry v 0 = 0 then totalCount R first (varProfile v)
  else cellCount R cubicR first (pair (varPair v)) (profile (varProfile v))
    (outsideWord (varProfile v)) (varContactMate v)

def fibreEquiv (p : Fin 16) (j : Fin 3) (m : Fin 9 → Fin 9) :
    {c : Total R first p // actualMate R cubicR first p j c = m} ≃
    {c : Cell patch R cubicR (pair j) (profile p) (outsideWord p) (contactMate m) //
      History (series patch R) first c.field} where
  toFun c := ⟨⟨c.val.field,c.val.proper,c.val.local_eq,c.val.boundary_eq,by
      funext q
      apply contactOrder.injective
      have value := congrFun c.property (contactOrder q)
      simpa only [actualMate,contactMate,Equiv.symm_apply_apply,Equiv.apply_symm_apply] using value⟩,c.val.history⟩
  invFun c := ⟨⟨c.val.field,c.val.proper,c.val.local_eq,c.val.boundary_eq,c.property⟩,by
      funext q
      change contactOrder (physicalMate R cubicR _ _ (pair j) (contactOrder.symm q)) = m q
      rw [c.val.mate_eq]
      simp only [contactMate,Equiv.apply_symm_apply,Equiv.symm_apply_apply]⟩
  left_inv _ := by apply Subtype.ext;apply Total.ext;rfl
  right_inv _ := by apply Subtype.ext;apply Cell.ext;rfl

theorem partition_counts (p : Fin 16) (j : Fin 3) (ids : List Nat)
    (roles : ∀ v ∈ ids, varEntry v 0 = 1 ∧ varProfile v = p ∧ varPair v = j)
    (nodup : (ids.map varMate).Nodup)
    (covers : ∀ c : Total R first p, actualMate R cubicR first p j c ∈ ids.map varMate) :
    totalCount R first p = mass (counts R cubicR first) ids := by
  have part := Compositional.FiniteObservationCount.partition (actualMate R cubicR first p j)
    (ids.map varMate) nodup covers
  simp only [List.map_map] at part
  trans (ids.map fun v => Nat.card {c : Total R first p // actualMate R cubicR first p j c = varMate v}).sum
  · exact part
  · unfold mass
    congr 1
    apply List.map_congr_left
    intro v member
    obtain ⟨mode,hp,hj⟩ := roles v member
    have eq := Nat.card_congr (fibreEquiv R cubicR first p j (varMate v))
    have value : counts R cubicR first v = cellCount R cubicR first (pair j)
        (profile p) (outsideWord p) (contactMate (varMate v)) := by
      unfold counts
      rw [mode]
      simp only [show ¬ (1:Nat)=0 by decide,ite_false]
      rw [hp,hj]
      rfl
    exact eq.trans value.symm

theorem actual_matching (p : Fin 16) (j : Fin 3) (c : Total R first p) :
    Compositional.BoundaryMatchingEnumeration.MatchingOn (activeContacts p j)
      (actualMate R cubicR first p j c) := by
  let rc := restrict₂ patch R c.field
  let proper := isProper_restrict₂ patch R c.proper
  have active (a : Fin 9) : pairActiveDart rc (pair j) (.inr (contactOrder.symm a)) ↔
      a ∈ activeContacts p j := by
    change pairActiveColor (pair j) (word rc (contactOrder.symm a)) ↔ _
    rw [show word rc = outsideWord p from c.boundary_eq]
    simp only [activeContacts,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨?_,?_,?_⟩
  · intro a
    simp only [actualMate,Equiv.symm_apply_apply,physicalMate_involutive,Equiv.apply_symm_apply]
  · intro a ha
    have member := (physicalMate_active_iff R cubicR rc proper (pair j) (contactOrder.symm a)).mpr
      ((active a).mpr ha)
    constructor
    · apply (active _).mp
      simpa only [actualMate,Equiv.symm_apply_apply] using member
    · intro same
      apply physicalMate_ne_of_active R cubicR rc proper (pair j) (contactOrder.symm a)
        ((active a).mpr ha)
      have eq := congrArg contactOrder.symm same
      simpa only [actualMate,Equiv.symm_apply_apply] using eq
  · intro a inactive
    have sourceInactive : ¬ pairActiveDart rc (pair j) (.inr (contactOrder.symm a)) :=
      fun h => inactive ((active a).mp h)
    exact (congrArg contactOrder (physicalMate_eq_self_of_inactive R cubicR rc proper
      (pair j) (contactOrder.symm a) sourceInactive)).trans (contactOrder.apply_symm_apply a)

theorem matching_candidate (p : Fin 16) (j : Fin 3) (c : Total R first p) :
    actualMate R cubicR first p j c ∈ matchingCandidates p j := by
  let xs := (List.finRange 9).filter fun q => q ∈ activeContacts p j
  have nodup : xs.Nodup := (List.nodup_finRange 9).filter _
  have size : xs.length ≤ 9 := by
    have h : xs.length ≤ (List.finRange 9).length := List.length_filter_le _ _
    simpa only [List.length_finRange] using h
  have same : xs.toFinset = activeContacts p j := by ext a;simp [xs]
  have matching : Compositional.BoundaryMatchingEnumeration.MatchingOn xs.toFinset
      (actualMate R cubicR first p j c) := by rw [same];exact actual_matching R cubicR first p j c
  exact Compositional.BoundaryMatchingEnumeration.exhaustive 9 xs _ nodup size matching

variable (noncrossing : ∀ (c : Coloring R) (proper : IsProper c) (j : Fin 3),
  Compositional.CyclicBoundaryMatching.IsNoncrossingMatching
    (fun a => contactOrder (physicalMate R cubicR c proper (pair j) (contactOrder.symm a))))

include noncrossing in
theorem partition_coverage (r : Fin 102) (covers : L0BlueCountRows.coversMatchings r = true)
    (c : Total R first (L0BlueCountRows.sourceProfile r)) :
    actualMate R cubicR first (L0BlueCountRows.sourceProfile r) (L0BlueCountRows.moving r) c ∈
      (L0BlueCountRows.members (L0BlueCountRows.sourceProfile r) (L0BlueCountRows.moving r)).map varMate := by
  have currentNC := noncrossing (restrict₂ patch R c.field) (isProper_restrict₂ patch R c.proper)
    (L0BlueCountRows.moving r)
  have guard : decide (Compositional.CyclicBoundaryMatching.IsNoncrossingMatching
      (actualMate R cubicR first (L0BlueCountRows.sourceProfile r) (L0BlueCountRows.moving r) c)) = true :=
    decide_eq_true currentNC
  have accepted := List.all_eq_true.mp covers _
    (matching_candidate R cubicR first (L0BlueCountRows.sourceProfile r) (L0BlueCountRows.moving r) c)
  rw [guard] at accepted
  obtain ⟨v,member,value⟩ := List.any_eq_true.mp accepted
  exact List.mem_map.mpr ⟨v,member,of_decide_eq_true value⟩

theorem linear_balance (r : Fin 102) (lhs rhs : List Nat)
    (linear : L0BlueCountRows.LinearRow r lhs rhs)
    (balance : mass (counts R cubicR first) lhs = mass (counts R cubicR first) rhs) :
    mass (counts R cubicR first) L0BlueCountCertificate.rows[r.val]!.1 =
      mass (counts R cubicR first) L0BlueCountCertificate.rows[r.val]!.2 := by
  rcases linear with h | h
  · simpa only [h] using balance
  · simpa only [h] using balance.symm

include noncrossing in
theorem partition_row (r : Fin 102) (valid : L0BlueCountRows.Partition r) :
    mass (counts R cubicR first) L0BlueCountCertificate.rows[r.val]!.1 =
      mass (counts R cubicR first) L0BlueCountCertificate.rows[r.val]!.2 := by
  obtain ⟨⟨⟨bound,hprofile⟩,mode⟩,covers,nodup,linear⟩ := valid
  have roles (v : Nat) (member : v ∈ L0BlueCountRows.members
      (L0BlueCountRows.sourceProfile r) (L0BlueCountRows.moving r)) :
      varEntry v 0 = 1 ∧ varProfile v = L0BlueCountRows.sourceProfile r ∧
        varPair v = L0BlueCountRows.moving r := by
    exact of_decide_eq_true (List.mem_filter.mp member).2
  have eq := partition_counts R cubicR first (L0BlueCountRows.sourceProfile r) (L0BlueCountRows.moving r)
    (L0BlueCountRows.members (L0BlueCountRows.sourceProfile r) (L0BlueCountRows.moving r)) roles nodup
    (partition_coverage R cubicR first noncrossing r covers)
  apply linear_balance R cubicR first r _ _ linear
  simpa only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    counts,mode,ite_true,hprofile] using eq

theorem observed_word (c : Coloring (series patch R)) :
    L0RimCoclosure.orderedWord nativeOrder c =
      observationWord (restrict₁ patch R c) (word (restrict₂ patch R c)) := by
  funext p
  fin_cases p <;> rfl

theorem initial_positive (proper : IsProper first)
    (local_eq : restrict₁ patch R first = profile 9)
    (boundary_eq : word (restrict₂ patch R first) = outsideWord 9) :
    0 < counts R cubicR first L0BlueCountCertificate.distinguished := by
  have value : varEntry L0BlueCountCertificate.distinguished 0 = 0 ∧
      varProfile L0BlueCountCertificate.distinguished = 9 := by decide +kernel
  simp only [counts,value.1,ite_true,value.2,totalCount]
  have : Nonempty (Total R first 9) := ⟨⟨first,proper,local_eq,boundary_eq,.nil first⟩⟩
  exact Nat.card_pos

end
end Mettapedia.GraphTheory.FourColor.L0BluePhysicalCounts
