import Mettapedia.Combinatorics.WitnessRigidity.ControllerCut

/-!
# Realizing the return bound with a single pause

Start with the fastest word and insert P − Q bottom actions just
before the last Q letters. The second occurrence then lines up with
a shift of Q in the original word, even though its actual shift is P.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open Finset Controller Controller.Clock Function

variable {m p r P Q N : ℕ} {s : Finset (Fin m)}

theorem pause (hm : 0 < m) (val : value s = N) (long : p*r < N)
    (pos : 0 < Q) (bound : Q ≤ P) (fits : P ≤ p*r) (div : p ∣ P)
    (room : N + (P-Q) < p*r + low Q) :
    ∃ K : Clock p r (Fin m), run K.next K.out univ s K.start (N + (P-Q)) = ∅ := by
  let T := N + (P-Q)
  have short := low_le pos
  have full := (value_mono (subset_univ s)).trans_lt (Nat.lt_succ_self _)
  rw [Nat.succ_eq_add_one,value_full,val] at full
  let z : Fin m := ⟨0,hm⟩
  let code (j : ℕ) : Fin m := ⟨orderTwo j % m,Nat.mod_lt _ hm⟩
  have good : ∀ j, 0 < j → j ≤ N → (code j).val = orderTwo j := by
    intro j hj lt
    exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((low_le hj).trans_lt (lt.trans_lt full)))
  let w (i : ℕ) := if i < N-Q then code (N-i) else
    if i < T-Q then z else code (T-i)
  have same : ∀ i, p*r ≤ i → i < T → w i = w (i-P) := by
    intro i hi lt
    have sh := low_add (P := Q) (show 0 < T-i by omega) (by omega)
    rw [show T-i+Q = N-(i-P) by omega] at sh
    simp only [w,ite_eq_right (show ¬i < N-Q by omega),ite_eq_right (show ¬i < T-Q by omega),
      ite_eq_left (show i-P < N-Q by omega),code,sh]
  obtain ⟨K,word⟩ := (trace_iff w p r T).mpr ⟨P,by omega,fits,div,same⟩
  have first : value (run K.next K.out univ s K.start (N-Q)) + (N-Q) = N := by
    apply prefix_value _ _ val (by omega)
    intro i lt
    change (K.emit i).val = _
    rw [word i (by omega)]
    simp only [w,ite_eq_left lt]
    exact good _ (by omega) (by omega)
  have sub : run K.next K.out univ s K.start (T-Q) ⊆ run K.next K.out univ s K.start (N-Q) := by
    apply pad_zero _ _ (by omega)
    intro i hi lt
    change (K.emit i).val = _
    rw [word i (by omega)]
    simp [w,hi.not_gt,lt,z]
  refine ⟨K,?_⟩
  change run K.next K.out univ s K.start T = ∅
  rw [show T = T-Q+Q by omega,run_add]
  apply run_restrict K.next K.out Subset.rfl sub
  apply (fastest _ _ (by omega) _).mpr
  intro i lt
  rw [← iterate_add_apply]
  change (K.emit (i+(T-Q))).val = _
  rw [word _ (by omega)]
  simp only [w,ite_eq_right (show ¬ i+(T-Q) < N-Q by omega),
    ite_eq_right (show ¬ i+(T-Q) < T-Q by omega),show T-(i+(T-Q)) = Q-i by omega]
  exact good _ (by omega) (by omega)

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
