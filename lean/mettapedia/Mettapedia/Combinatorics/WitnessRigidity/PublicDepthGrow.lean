import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthBalance

/-!
# Short binary realizations of large families
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
variable {k r : ℕ}
def Compiled (a : Family m d) (r : ℕ) := ∀ i, Fits r (a.play i)

theorem Compiled.expand {a : Family (m+1) d} (h : Compiled a r)
    (hu : 0 < m) (hk : m+1 ≤ 2^k) : Compiled (a.expand hu) (r+k) := by
  intro i
  exact Fits.swap (balance (fun j => a.play (j,word i j)) (fun _ => h _) (by simpa using hk))

theorem eight : ∃ a : Family 8 15, Compiled a 17 := by
  have ha : Compiled seed 13 := binary_seed
  have hb : Compiled (seed.expand (by decide)) 15 :=
    ha.expand (k := 2) (by decide) (by decide)
  exact ⟨_,hb.expand (k := 2) (by decide) (by decide)⟩

theorem growth (r : ℕ) (h : 3 ≤ r) : 2*r+2 ≤ 2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ]; omega

theorem pool (k : ℕ) :
    ∃ m d, 8 ≤ m ∧ 2^k ≤ m ∧ ∃ a : Family m d, Compiled a (17+2*k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hn : k = 0
    · subst k
      obtain ⟨a,ha⟩ := eight
      exact ⟨8,15,by decide,by decide,a,ha⟩
    obtain ⟨m,d,hm,hu,a,ha⟩ := ih (k/2) (by omega)
    have hh : k+1 ≤ m := by
      by_cases he : 3 ≤ k / 2
      · have hb := growth _ he
        omega
      omega
    by_cases he : 2^k ≤ m
    · exact ⟨m,d,hm,he,a,fun i => (ha i).raise (by omega)⟩
    obtain _|m := m
    · omega
    have hg := Nat.pow_le_pow_right (n := 2) (by decide) (show k ≤ m by omega)
    have hb := ha.expand (k := k) (by omega) (by omega)
    exact ⟨_,_,by omega,hg,_,fun i => (hb i).raise (by omega)⟩

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
