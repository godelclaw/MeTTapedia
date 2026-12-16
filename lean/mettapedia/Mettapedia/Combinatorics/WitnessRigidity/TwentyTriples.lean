import Mettapedia.Combinatorics.WitnessRigidity.BasisTest
import Mettapedia.Combinatorics.WitnessRigidity.Affine

/-!
# Interpolating on the twelve full words

Fix one input sign to +1 in the ternary conference matrix example.
There are twelve good inputs and twenty others. Index the latter by
the triples of zero output positions. After subtracting an interpolant
through eleven good points, a quadratic evaluates on the remaining
twenty as the sum of three colors. One color may be taken to be zero.
All lookup data are checked on monomials.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ConferenceSection



def good (i : ℕ) := (0xeef17b41cd51061 >>> (5*i)) % 32
def bad (i : ℕ) := (0x7f051955093fb2cd140bfd0d3 >>> (5*i)) % 32
def labels (i : ℕ) := (0xe34b1ccaa6a658ec6966554d8d32c7 >>> (6*i)) % 64

def affine : ℕ := 0x418011020006a001258004018011860001240029500098801105004480002a4004a6800268000694002980041440126a00005801252
def recon : ℕ := 0x22a69885810204102aa9a80121005545902500255652595954460004000244201011a101aaaa22290025565599594446810205002aa9a2
def weights : ℕ := 0x46a91188000011a0006462400002911900000000000626240000000000000000000000

def feature (i : Fin 6) (x : ℕ) : F :=
  if i.val = 5 ∨ x.testBit i.val then 1 else 0

def pair (i j : Fin 6) (x : ℕ) := feature i x * feature j x

def coeff (data k : ℕ) : F :=
  match (data >>> (2*k)) % 4 with
  | 0 => 0
  | 1 => 1
  | _ => -1

def dot (u v : ℕ → F) : ℕ → F
  | 0 => 0
  | n+1 => dot u v n + u n * v n

def predict (data : ℕ) (g : ℕ → F) (t : ℕ) :=
  dot (fun j => coeff data (11*t + j)) (fun j => g (good j)) 11

def triple (u : ℕ → F) (t : ℕ) :=
  dot (fun j => if (labels t).testBit j then 1 else 0) u 5

def color (i j : Fin 6) (k : ℕ) := coeff weights (5*(6*j.val + i.val) + k)

def AffineRule (g : ℕ → F) :=
  ∀ t : Fin 20, g (bad t.val) = predict affine g t.val

def Rule (g : ℕ → F) :=
  ∃ u : ℕ → F, ∀ t : Fin 20, g (bad t.val) = predict recon g t.val + triple u t.val

theorem affine_features (i : Fin 6) : AffineRule (feature i) := by
  unfold AffineRule
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem pair_features (i j : Fin 6) : Rule (pair i j) := by
  refine ⟨color i j,?_⟩
  revert i j
  decide +kernel

theorem dot_add (w u v : ℕ → F) (n : ℕ) :
    dot w (fun i => u i + v i) n = dot w u n + dot w v n := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [dot,dot,dot,ih]; ring

theorem dot_scale (w u : ℕ → F) (n : ℕ) (c : F) :
    dot w (fun i => c*u i) n = c * dot w u n := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [dot,dot,ih]; ring

theorem dot_zero {w u : ℕ → F} {n : ℕ} (h : ∀ i, i < n → u i = 0) :
    dot w u n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot,h n (by omega),ih (fun _ a => h _ (by omega)),mul_zero,add_zero]

theorem predict_zero (data : ℕ) {g : ℕ → F} (h : ∀ i, i < 12 → g (good i) = 0) (t : ℕ) :
    predict data g t = 0 := dot_zero (fun i hi => h i (by omega))

theorem affine_law : LinearLaw AffineRule := by
  constructor
  · intro t
    exact (predict_zero _ (fun _ _ => rfl) _).symm
  · intro u v hu hv t
    change u _ + v _ = _
    rw [hu t,hv t]
    exact (dot_add _ (fun i => u (good i)) (fun i => v (good i)) _).symm
  · intro c u hu t
    change c * u _ = _
    rw [hu t]
    exact (dot_scale _ (fun i => u (good i)) _ c).symm

theorem quadratic_law : LinearLaw Rule := by
  constructor
  · refine ⟨fun _ => 0,fun t => ?_⟩
    rw [predict_zero _ (fun _ _ => rfl),triple,dot_zero (fun _ _ => rfl),zero_add]
  · rintro u v ⟨w,hu⟩ ⟨z,hv⟩
    refine ⟨fun i => w i + z i,fun t => ?_⟩
    change u _ + v _ = _
    rw [hu t,hv t,add_add_add_comm]
    unfold predict triple
    rw [dot_add _ w z,dot_add _ (fun i => u (good i)) (fun i => v (good i))]
  · rintro c u ⟨w,hu⟩
    refine ⟨fun i => c*w i,fun t => ?_⟩
    change c * u _ = _
    rw [hu t,mul_add]
    unfold predict triple
    rw [dot_scale _ w,dot_scale _ (fun i => u (good i))]

end ConferenceSection

end Mettapedia.Combinatorics.WitnessRigidity
