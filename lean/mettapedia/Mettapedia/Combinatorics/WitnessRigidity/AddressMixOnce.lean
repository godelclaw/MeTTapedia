import Mettapedia.Combinatorics.WitnessRigidity.AddressMixScan

/-!
# From complete traces to a globally read-once program
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead ResidualMemory SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I B A : Type} {L : List I} {w : Bits (I ⊕ B)}

variable {J Q : Type} {M : Machine J Q} {x : Bits J} {p q : Q} {l : List J}

theorem finite_win (h : Halt M x M.start l q) : Wins M x ↔ M.final q := by
  constructor
  · rintro ⟨t,ht,hf⟩
    obtain ⟨_,hk,_⟩ := reached ht
    rw [(h.unique hk).2]
    exact hf
  exact fun hf => ⟨l.length,by rw [atState,h.runs.1];exact ⟨h.terminal,hf⟩⟩

theorem fresh (h : Halt M x p l q) (hl : l.Nodup) {t : ℕ} {i : J}
    (hi : M.query (run M x p t) = some i) :
    i ∈ l ∧ i ∉ SkipProgram.read M x p t := by
  induction h generalizing t with
  | @stop s he =>
    have hh : run M x s t = s :=
      Function.iterate_fixed (show step M x s = s by simp [step,he]) t
    rw [hh,he] at hi
    contradiction
  | @ask p j l q he _ ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    cases t with
    | zero =>
      change M.query p = _ at hi
      obtain rfl := Option.some.inj (hi.symm.trans he)
      simp [SkipProgram.read]
    | succ t =>
      have hh : run M x p (t+1) = run M x (M.next p (x j)) t := by
        simp [run,Function.iterate_succ_apply,step,he]
      obtain ⟨ha,hb⟩ := ih ht (hh ▸ hi)
      have hn' : i ≠ j := fun e => hn (e ▸ ha)
      exact ⟨List.mem_cons_of_mem _ ha,by simp [SkipProgram.read,step,here,he,hb,hn']⟩

namespace Scan

theorem once (hl : L.Nodup) (z : B ⊕ Bool) : (path L z).Nodup := by
  have hh : (L.map (Sum.inl : I → I ⊕ B)).Nodup := hl.map Sum.inl_injective
  cases z with
  | inl b => simp [path,extra,List.nodup_append,hh]
  | inr d => simpa [path,extra] using hh

theorem free (s : Scan I B A) (hl : L.Nodup) : Free (s.program L) :=
  fun w _ _ hi => (fresh (s.history L w) (once hl _) hi).2

theorem wins (s : Scan I B A) (L : List I) (w : Bits (I ⊕ B)) :
    Wins (s.program L) w ↔ answer w (s.finish L w s.start) = true := by
  rw [finite_win (s.history L w)]
  simp [program]

theorem size (L : List I) [Fintype B] [Fintype A] :
    Fintype.card (State L B A) = L.length * Fintype.card A + (Fintype.card B + 2) := by
  simp [State]

end Scan

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
