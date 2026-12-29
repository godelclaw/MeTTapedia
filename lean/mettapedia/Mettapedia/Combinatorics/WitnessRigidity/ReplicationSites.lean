import Mettapedia.Combinatorics.WitnessRigidity.ReplicationPrivate

/-!
# Each address shared by two windows is a retested variable
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram SkipLoad
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {x y : Bits I} {s q : Q}
variable {t u v k b i j : ℕ}

variable [Fintype I] {g : ℕ → ℕ} {a c : Fin b} {p : I}

/-- Count each retested variable once, whatever its later multiplicity. -/
def retested (M : Machine I Q) (x : Bits I) (s : Q) (t : ℕ) :=
  univ.filter fun p => ∃ u v, u < v ∧ v < t ∧
    M.query (run M x s u) = some p ∧ M.query (run M x s v) = some p

theorem mem_retested : p ∈ retested M x s t ↔
    ∃ u v, u < v ∧ v < t ∧ M.query (run M x s u) = some p ∧
      M.query (run M x s v) = some p := by simp [retested]

theorem retested_mono (M : Machine I Q) (x : Bits I) (s : Q) (hu : u ≤ t) :
    retested M x s u ⊆ retested M x s t := by
  intro p hp
  obtain ⟨i,j,hij,hj,hi,hj'⟩ := mem_retested.mp hp
  exact mem_retested.mpr ⟨i,j,hij,hj.trans_le hu,hi,hj'⟩

theorem First.probe_in (ht : First M x t) (hg : Cuts g b t)
    (hp : p ∈ (pieces M x b g a).reads x) :
    ∃ u, g a.val ≤ u ∧ u < g (a.val+1) ∧ M.query (run M x M.start u) = some p := by
  rw [ht.read_interval hg,first_time] at hp
  obtain ⟨u,hu,he⟩ := hp
  exact ⟨g a.val + u,by omega,by omega,by rw [split_run,he]⟩

theorem First.again (ht : First M x t) (hg : Cuts g b t) (h : a < c)
    (ha : p ∈ (pieces M x b g a).reads x) (hc : p ∈ (pieces M x b g c).reads x) :
    p ∈ retested M x M.start t := by
  obtain ⟨u,_,hu,he⟩ := ht.probe_in hg ha
  obtain ⟨v,hv,hv',he'⟩ := ht.probe_in hg hc
  exact mem_retested.mpr ⟨u,v,hu.trans_le ((hg.mono h).trans hv),
    hv'.trans_le ((hg.mono c.isLt).trans_eq hg.last),he,he'⟩

theorem First.repeated_sub (ht : First M x t) (hg : Cuts g b t) :
    repeated (pieces M x b g) x ⊆ retested M x M.start t := by
  intro p hp
  obtain ⟨a,c,h,ha,hc⟩ := repeated_iff.mp hp
  rcases lt_or_gt_of_ne h with h|h
  · exact ht.again hg h ha hc
  · exact ht.again hg h hc ha

def Within (M : Machine I Q) (x : Bits I) (r : ℕ) :=
  ∃ t, accept M (run M x M.start t) ∧ (retested M x M.start t).card ≤ r

theorem Within.first {r : ℕ} (h : Within M x r) :
    ∃ t, First M x t ∧ (retested M x M.start t).card ≤ r := by
  obtain ⟨t,ht,hr⟩ := h
  obtain ⟨u,hu,hh⟩ := first_le ht
  exact ⟨u,hh,(card_le_card (retested_mono M x M.start hu)).trans hr⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
