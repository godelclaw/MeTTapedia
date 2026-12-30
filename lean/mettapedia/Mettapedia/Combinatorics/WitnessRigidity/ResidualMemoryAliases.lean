import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryGlue

/-!
# At most a factor of two per duplicated source site
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram ProbeProjection Replication
open scoped Classical

noncomputable section

variable {I J Q : Type*} {p : Wiring I J} {M : Machine J Q}
variable {i : I} {j : J} {d : Bool} {f : Test I} {g : Test J}
variable {S : Set (Test I)} {T : Set (Test J)} {b k : ℕ}

def freeze (p : Wiring I J) (i : I) (d : Bool) : Wiring I J where
  tap j := if p.tap j = some i then none else p.tap j
  mask j := if p.tap j = some i then d ^^ p.mask j else p.mask j

theorem frozen (p : Wiring I J) (g : Test J) (i : I) (d : Bool) :
    project (freeze p i d) g = fixBit (project p g) i d := by
  funext x
  apply congrArg g
  funext j
  cases h : p.tap j with
  | none => simp [Wiring.bit,freeze,h]
  | some v =>
    by_cases hv : v = i
    · subst v; simp [Wiring.bit,freeze,h]
    · simp [Wiring.bit,freeze,h,hv]

theorem tap_frozen {u : I} (h : (freeze p i d).tap j = some u) :
    p.tap j = some u ∧ u ≠ i := by
  change (if p.tap j = some i then none else p.tap j) = some u at h
  split at h
  · contradiction
  · exact ⟨h,by grind⟩

variable [Fintype I] [Fintype J]

omit [Fintype I] in
theorem alias_drop (hi : i ∈ aliases p univ) (d : Bool) :
    (aliases (freeze p i d) univ).card < (aliases p univ).card := by
  apply card_lt_card
  have h (u : I) (hu : u ∈ aliases (freeze p i d) univ) :
      u ∈ aliases p univ ∧ u ≠ i := by
    obtain ⟨j,hj,k,hk,hn,he,hf⟩ := mem_aliases.mp hu
    exact ⟨mem_aliases.mpr ⟨j,hj,k,hk,hn,(tap_frozen he).1,(tap_frozen hf).1⟩,
      (tap_frozen he).2⟩
  exact ⟨fun u hu => (h u hu).1,fun hs => (h i (hs hi)).2 rfl⟩

theorem Fits.project (h : Fits g k) (p : Wiring I J) (hb : (aliases p univ).card ≤ b) :
    Fits (project p g) (k*2^b) := by
  induction b generalizing p with
  | zero =>
    have hp := (aliases_empty p univ).mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero hb))
    obtain ⟨T,hg,ht,hu,hn⟩ := h
    rw [pow_zero,mul_one]
    refine ⟨_,Set.mem_image_of_mem _ hg,ht.project hp,hu.project p,?_⟩
    have h' (e : Fintype (↥(ResidualMemory.project p '' T))) :
        @Fintype.card _ e ≤ k+1 := by
      rw [Subsingleton.elim e (T.fintypeImage (ResidualMemory.project p))]
      exact (project_size p T).trans hn
    exact h' _
  | succ b ih =>
    by_cases he : aliases p univ = ∅
    · obtain ⟨U,hf,hs,hu,hn⟩ := ih p (by simp [he])
      exact ⟨U,hf,hs,hu,hn.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))) _)⟩
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
    have hc (d : Bool) : Fits (fixBit (ResidualMemory.project p g) i d) (k*2^b) := by
      rw [← frozen]
      exact ih _ (by have := alias_drop hi d;omega)
    rw [pow_succ,← mul_assoc,mul_two]
    exact glue (hc false) (hc true)

theorem projection (h : Closed T) (hg : g ∈ T) (p : Wiring I J)
    (hb : (aliases p univ).card ≤ b) :
    ∃ S : Set (Test I), project p g ∈ S ∧ Closed S ∧
      Fintype.card S ≤ (Fintype.card T - 1) * 2^b + 1 := by
  by_cases hf : Flat g
  · have hh : Flat (project p g) := fun _ _ => hf _ _
    have hs : Closed ({project p g} : Set (Test I)) := by
      rintro _ h hn
      obtain rfl := Set.mem_singleton_iff.mp h
      exact (hn hh).elim
    refine ⟨_,Set.mem_singleton _,hs,?_⟩
    rw [← Set.toFinset_card]
    simp
  have ht : Fits g (Fintype.card T-1) := ⟨T,hg,h,h.full hg hf,by omega⟩
  obtain ⟨S,hg,hs,_,hn⟩ := ht.project p hb
  exact ⟨S,hg,hs,hn⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
